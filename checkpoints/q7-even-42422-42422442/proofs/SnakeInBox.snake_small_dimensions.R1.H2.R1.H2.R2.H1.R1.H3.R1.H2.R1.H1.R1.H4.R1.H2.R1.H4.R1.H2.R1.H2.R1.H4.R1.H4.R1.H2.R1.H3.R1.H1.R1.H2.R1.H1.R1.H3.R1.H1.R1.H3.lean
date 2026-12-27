import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 9002947964452679057476) (lf 57349)) (node (lf 128104984289417) (lf 17046831230) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 131953610063926) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856946225) (lf 882809985133166604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 92919001325701) (lf 107212584878104) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390276241) (lf 109961363914776) (lf 97318390276241) (lf 97318390276241)) (node (lf 131955422773448) (lf 900819986133090358) (lf 131955422773448) (lf 131955422773448)) (node (lf 7986896951) (lf 129749620326420) (lf 7986896951) (lf 7986896951))) (node (node (lf 46730922074117) (lf 12483584058) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115288719513) (lf 9371765731446508404766) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990887) (lf 738665108095467528) (lf 1990887) (lf 1990887)) (node (lf 141304291852480) (lf 1062940778772791334) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 10773348921001831055364) (lf 13087244384) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1144019871287656606) (lf 1409108) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 136904835899561) (lf 936823494652952584) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244337) (lf 8781713125362212110384) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3375473) (lf 1153052362329145452) (lf 1597587)) (node (lf 129205167038635) (lf 1144019868133081152) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 113262583201856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 141303419363561) (lf 140753326931980) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11476787339) (lf 900827138461597726) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 864774697781821464) (lf 133603213631667) (lf 133603213631667)) (node (lf 974871) (lf 1116994970223116346) (lf 974871) (lf 974871)) (node (lf 13872496543862660726840) (lf 792723698397610020) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10671546503) (lf 16107044899) (lf 10671546503) (lf 10671546503)) (node (lf 33539064487979) (lf 86867861733406) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 7010402333927667777544) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 7231916403891613597738) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952352403462) (lf 94568604368926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744817) (lf 12482723886) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235)) (node (lf 3178813) (lf 7231979461982978293816) (lf 3178813) (lf 3178813)))) (node (node (node (lf 107763146489989) (lf 3219847) (lf 107763146489989) (lf 107763146489989)) (node (lf 129754184655012) (lf 9664692308) (lf 129754184655012) (lf 129754184655012)) (node (lf 12249124497688531337228) (lf 786508) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9445818464107210014928) (lf 765690006005432334) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9961593105864873598986) (lf 107213659013160) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93696104730989123407757334) (lf 756691601904173086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 105561438552128) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302812229816) (lf 1062939679261163556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2080595987) (lf 107214598209590) (lf 2080595987) (lf 2080595987)) (node (lf 1564735) (lf 100066832859176) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 1153011673687425032) (lf 7047274535) (lf 7047274535)) (node (lf 3227925) (lf 1153035865225297962) (lf 3227925) (lf 3227925))) (node (node (lf 57727649128487) (lf 864783497096069160) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 864793387331960878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080994218402152620) (lf 882795691481792524) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3260741) (lf 882809985133166652) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 107212585435160) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 756688303369289752) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 16107044960) (lf 1712209) (lf 1712209)) (node (lf 66528306045013) (lf 8560226076996030562318) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14026940559) (lf 105557613084718) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651826838) (lf 1144001175226794014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315920) (lf 1080977167783559246) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544365527102) (lf 8781713118765142343716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1581209) (lf 109964249628744) (lf 1581209) (lf 1581209)) (node (lf 69823216705567) (lf 864783495753891880) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642341) (lf 8560081958509419560968) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 140749300006960) (lf 3260709) (lf 3260709))) (node (node (lf 92919941079177) (lf 9664462894) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 6443073582) (lf 15503843527) (lf 15503843527)) (node (lf 110620845065368920025317422) (lf 1044931877552914444) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359063) (lf 1071986461069115452) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 8781713136357328388164) (lf 77978150488493595035746308)) (node (lf 8560081976655523119240) (lf 100065222492214) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 105565599039546) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722695761) (lf 1062957271447273484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 110512261243017) (lf 107212585271320) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030833297) (lf 10201333784) (lf 132503030833297) (lf 132503030833297)) (node (lf 696403) (lf 1080963973643862070) (lf 696403) (lf 696403)) (node (lf 17114800375) (lf 140753326931988) (lf 17114800375) (lf 17114800375))) (node (node (lf 1243039678253408260) (lf 12886237248) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 136901614297241) (lf 864777994974527518) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925315) (lf 855758700151930888) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 7674728331454972461094) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565637) (lf 139651063988348) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356260913) (lf 1409148) (lf 35738356260913) (lf 35738356260913)) (node (lf 132506789159081) (lf 7231979435594699227144) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195187) (lf 1062947375842558002) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578930204834) (lf 1080973871396290632) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7181262859) (lf 136352327729216) (lf 7181262859) (lf 7181262859)) (node (lf 141303419363505) (lf 6125057700878335901710) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 147339658502154) (lf 1080971123556745246) (lf 147339658502154) (lf 147339658502154)) (node (lf 1089973376620322978) (lf 900803493458673688) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777815) (lf 927847081589702720) (lf 1777815) (lf 1777815)) (node (lf 141303956300009) (lf 8560081973902582349860) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1253401) (lf 16644595832) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 1144001175227203614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 1152999579059339272) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 1153019372550635562) (lf 3326217) (lf 3326217))) (node (node (lf 819747502366670982) (lf 837756401773658142) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 17248559289) (lf 13825065006) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 1153051256106614792) (lf 1941613) (lf 1941613)) (node (lf 3309885) (lf 7674728341350577111096) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060971) (lf 139647641436256) (lf 61026184060971) (lf 61026184060971)) (node (lf 100948774286038799349235726) (lf 17046683724) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9445818463007429755056) (lf 8560081961807954444302) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 113809185431687) (lf 1409091) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015777091751) (lf 7600815249972386922526) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 1080973869248512072) (lf 16711885001) (lf 16711885001)) (node (lf 8523849851) (lf 8707718976887310499876) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302559) (lf 107214866579514) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 113260972589096) (lf 69823350956091) (lf 69823350956091)) (node (lf 16577798375) (lf 7674593206973476683784) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 1153055656434892842) (lf 3408153) (lf 3408153))) (node (node (lf 31339370061861) (lf 92368641196072) (lf 31339370061861) (lf 31339370061861)) (node (lf 109964384813188) (lf 105558217064494) (lf 109964384813188) (lf 109964384813188)) (node (lf 1957999) (lf 1071946878649925644) (lf 1957999) (lf 1957999)) (node (lf 3424585) (lf 140750239547452) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740061028098481635332) (lf 1597584) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585039) (lf 94568200912920) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 136355548954736) (lf 53331750412361) (lf 53331750412361)) (node (lf 136355885498596) (lf 1153035863346249742) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 114910844559497) (lf 13086916654) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737953558553) (lf 109961766567966) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 8322285652) (lf 843877) (lf 843877)) (node (lf 141304358953151) (lf 1153055656032239652) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 303139) (lf 109964250021960) (lf 303139) (lf 303139)) (node (lf 69823216607263) (lf 927833890537193512) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129453998121) (lf 7674647250169005228040) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 7674728336952530599984) (lf 3211559) (lf 3211559))) (node (node (lf 128104984289447) (lf 139647641436206) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874311) (lf 8322187310) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192058063) (lf 882806686598234124) (lf 132507192058063) (lf 132507192058063)) (node (lf 3391835) (lf 7674728344649111994430) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 8707908152260916215888) (lf 1597573)) (node (lf 1400875) (lf 864793392700719162) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 12482936890) (lf 128107668971721) (lf 128107668971721)) (node (lf 13577312605488510992464) (lf 1044949469739221004) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7379454317793767399558) (lf 10603487262) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1080969475564830864) (lf 139648178307096) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 12544308436063486623764) (lf 864793388674187322) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783975) (lf 6789149506826970382372) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563219) (lf 1597516) (lf 2080563219) (lf 2080563219)) (node (lf 136901614182553) (lf 9150449838557864919070) (lf 136901614182553) (lf 136901614182553)) (node (lf 1876069) (lf 1062924286097981448) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8707800042780114944038) (lf 3227907) (lf 3227907))) (node (node (lf 1026913085091496068) (lf 819738704729260056) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047702584) (lf 109962706124872) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8855486620552901755048) (lf 8560172030501967134728) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424567) (lf 8707908135768241799218) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 113259361976396) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 113263120072776) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057856689) (lf 7231862345302922264590) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 25840603750411) (lf 1144021518340046878) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 927825092565123096) (lf 1499191) (lf 1499191)) (node (lf 135254427353238) (lf 927847082797678656) (lf 135254427353238) (lf 135254427353238)) (node (lf 136905641238713) (lf 828752495416639524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330573028832560988180) (lf 1597564) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12752216242) (lf 819747494782418984) (lf 12752216242) (lf 12752216242)) (node (lf 15906676933) (lf 6789140484234552836104) (lf 15906676933) (lf 15906676933)) (node (lf 3260685) (lf 140748897353770) (lf 3260685) (lf 3260685))) (node (node (lf 1035927981061849222) (lf 927828394321231902) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 16643981358) (lf 565315) (lf 565315)) (node (lf 68726792429645) (lf 747675606019325964) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408193) (lf 9002947957855609290808) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994319) (lf 1144050654458658936) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858267791) (lf 136353267253326) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 1062927584633257998) (lf 16443662515) (lf 16443662515))) (node (node (lf 927820697673220230) (lf 376867) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642841255) (lf 94568603811870) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 1080973869248675912) (lf 1007691) (lf 1007691)) (node (lf 8523833403) (lf 8781532974780047196196) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777367054) (lf 107215269298240) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356146207) (lf 136350717116456) (lf 35738356146207) (lf 35738356146207)) (node (lf 16040911047) (lf 7231889363602151653384) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 9002839867066505691184) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999397) (lf 1144006673993547816) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 1080969471201902638) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 882796790993436684) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359055) (lf 140750642249788) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740205152083657170948) (lf 139651064135806) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416622121) (lf 10200924184) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843418185) (lf 139654620758136) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443654372) (lf 8781713106670514438158) (lf 16443654372) (lf 16443654372))) (node (node (lf 1543675923) (lf 10939760686) (lf 1543675923) (lf 1543675923)) (node (lf 35737953443865) (lf 10603986974) (lf 35737953443865) (lf 35737953443865)) (node (lf 942187) (lf 1144046255204073568) (lf 942187) (lf 942187)) (node (lf 140754603131070) (lf 8707655927592038826022) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1351843) (lf 13087014988) (lf 1351843) (lf 1351843)) (node (lf 140200686117047) (lf 1409070) (lf 140200686117047) (lf 140200686117047)) (node (lf 108807751456828358694338600) (lf 7674674271766769500168) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195179) (lf 1153029268558086192) (lf 3195179) (lf 3195179))) (node (node (lf 101716705222821) (lf 13422952520) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120437257) (lf 139646433230894) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144046262788374758) (lf 140749836845068) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3408225) (lf 9002947961154144174142) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1153055658985029712) (lf 1597575)) (node (lf 10994736874783047434250) (lf 900825488254632000) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7969930299079227113608) (lf 12483264570) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192107241) (lf 140751447654412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812045835) (lf 819744752982736926) (lf 1812045835) (lf 1812045835)) (node (lf 11289920813158002606098) (lf 837753100017549336) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 679959) (lf 102261024456762) (lf 679959) (lf 679959)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 786467) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120665752) (lf 8855337962174994251806) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 7047258149) (lf 6124958618387998687240) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 1153051258119880742) (lf 3318163) (lf 3318163))) (node (node (lf 88858040197222780681601030) (lf 1080947483117223960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691389105) (lf 131952938975308) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449976939) (lf 8707800026287440527368) (lf 7449976939) (lf 7449976939)) (node (lf 3211577) (lf 936849882932019256) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 96768634470564) (lf 9664692300) (lf 96768634470564) (lf 96768634470564)) (node (lf 12249124497688531386436) (lf 13422788680) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419314385) (lf 1153011674090078222) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 43433863667727) (lf 92365419511843) (lf 43433863667727) (lf 43433863667727)) (node (lf 93694038668630720082395158) (lf 1116976278525444120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901717) (lf 105559559405632) (lf 8120901717) (lf 8120901717)) (node (lf 141303956054201) (lf 9002839860469435924516) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416393353) (lf 17047249022) (lf 12416393353) (lf 12416393353)) (node (lf 173727132655674) (lf 92364614254632) (lf 173727132655674) (lf 173727132655674)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845)) (node (lf 3211535) (lf 8560172049193664806954) (lf 3211535) (lf 3211535))) (node (node (lf 22542605918217) (lf 1144001176435408926) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 100060658843694) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590604) (lf 1071934784021839884) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3547567) (lf 1153049060304551992) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 7084261376612771282968) (lf 25841409253391) (lf 25841409253391)) (node (lf 114363102445710) (lf 16107044948) (lf 114363102445710) (lf 114363102445710)) (node (lf 68727597867123) (lf 7674728318260832927758) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956873) (lf 107214597963822) (lf 9731956873) (lf 9731956873)) (node (lf 105015642742935) (lf 837756396002197534) (lf 105015642742935) (lf 105015642742935)) (node (lf 794719) (lf 131948912312396) (lf 794719) (lf 794719)) (node (lf 1711436586065690684) (lf 8781587017975575740452) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1302681) (lf 1116998268757762112) (lf 1302681) (lf 1302681)) (node (lf 34638576148511) (lf 837761896110571560) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076870068535266164902) (lf 792708305234821128) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 936845484885508144) (lf 3522847) (lf 3522847))) (node (node (lf 57727649128457) (lf 1179694) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 109956263641134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324271) (lf 96761050169356) (lf 69826438324271) (lf 69826438324271)) (node (lf 3211601) (lf 140751447654460) (lf 3211601) (lf 3211601)))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (node (lf 1369129474381430824) (lf 83571205586968) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 132505178595529) (lf 7600923349557583544374) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523817079) (lf 1062939679260966932) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422773267) (lf 12215148598) (lf 3422773267) (lf 3422773267)) (node (lf 11511056563710617518104) (lf 139648580960286) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1925349) (lf 936823495659749384) (lf 1925349) (lf 1925349)) (node (lf 141304358969585) (lf 8560118003799113007142) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1351717) (lf 13087014996) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 12886310976) (lf 140200551833759) (lf 140200551833759)) (node (lf 136904835915977) (lf 9002839845076273135624) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359023) (lf 1153035865627951152) (lf 3359023) (lf 3359023))) (node (node (lf 128105521160357) (lf 1179744) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 12214435894) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1144045712696983758) (lf 127550328635404) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3514795) (lf 1153055657777070142) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 1153035866970128452) (lf 90117)) (node (lf 128105521160329) (lf 900819990696493110) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035271) (lf 136351656640566) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856913489) (lf 936853181466918924) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 92919001391241) (lf 107212584943640) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030833321) (lf 10201169944) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912791167120) (lf 900819987475267638) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800679) (lf 17180360724) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243006692703223812) (lf 12482797626) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136902151184567) (lf 7084387480700872769566) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 792708304429219848) (lf 1892547) (lf 1892547)) (node (lf 141304291786944) (lf 140748628918310) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1315106069256880132) (lf 139651063988320) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1144019321196298398) (lf 1409120) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 128108474212521) (lf 1044909887320457224) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309873) (lf 1153051258790969392) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 1153055660864077932) (lf 7158066364012550996100)) (node (lf 129204227498123) (lf 109960827076680) (lf 129204227498123) (lf 129204227498123)) (node (lf 5302231115) (lf 12885590080) (lf 5302231115) (lf 5302231115)) (node (lf 132507192074449) (lf 140753461166092) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 147335430619140) (lf 107212987531294) (lf 147335430619140) (lf 147335430619140)) (node (lf 133602945163411) (lf 9150449835259330035736) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038938879508502) (lf 102262903668794) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496542763149099064) (lf 7010555471708161441828) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12282224791) (lf 16107044931) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487963) (lf 1080950779504492574) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852564517) (lf 7674485120582419595272) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 8560081977201117233194) (lf 3211529) (lf 3211529))) (node (node (lf 100616656707719) (lf 86871082647582) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559295) (lf 12885426222) (lf 17248559295) (lf 17248559295)) (node (lf 15906726059) (lf 8781695088973470040072) (lf 15906726059) (lf 15906726059)) (node (lf 3195197) (lf 8560145035292481929272) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 131951059927136) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 16107044940) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014896) (lf 792711603769704462) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9961593105864873598982) (lf 11543273518) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105015777091763) (lf 92369580261406) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 1144019866924875840) (lf 8120901705) (lf 8120901705)) (node (lf 9187586568371679461560) (lf 140748494700580) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2080595979) (lf 107214598307894) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244535) (lf 102265856147496) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449927719) (lf 6494001586253917896712) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 1153049059365027882) (lf 3277077) (lf 3277077))) (node (node (lf 31338833174537) (lf 900812294115098664) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 102260219002926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080994218402152620) (lf 936838887815544844) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3293509) (lf 936853181466918972) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852209159) (lf 1179683) (lf 40133852209159) (lf 40133852209159)) (node (lf 34637770711055) (lf 92369177608216) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523156041) (lf 16643981408) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329300565) (lf 8707800029585975410702) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114910844559503) (lf 107215269134382) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653868811560468630) (lf 100066161770526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315920) (lf 113258019946574) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884494345342271550) (lf 9003074047650059616292) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1581201) (lf 927851487487967304) (lf 1581201) (lf 1581201)) (node (lf 34638307647519) (lf 900812289551695912) (lf 34638307647519) (lf 34638307647519)) (node (lf 62129454227529) (lf 8707655911099364409352) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 7231979457584931782704) (lf 3309861) (lf 3309861))) (node (node (lf 128104447402149) (lf 131951059927086) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165191) (lf 131948912148526) (lf 13893165191) (lf 13893165191)) (node (lf 140203907735787) (lf 1062946276330831884) (lf 140203907735787) (lf 140203907735787)) (node (lf 3424599) (lf 1099008059235991612) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1153051260133146692) (lf 1106053)) (node (lf 8560118005452542083208) (lf 1116992772810670134) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 109963645616186) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722695729) (lf 1071964470836232204) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6198790635083801870468) (lf 1144021517937393688) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607913) (lf 131951596797976) (lf 132504104607913) (lf 132504104607913)) (node (lf 64327135043605) (lf 927841587118587958) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 140753461166100) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 106115288604825) (lf 7600923336363444011038) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990851) (lf 882780298318807048) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8707745999584586399782) (lf 3187075) (lf 3187075))) (node (node (lf 774711505958748292) (lf 711652313672171544) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356228145) (lf 17047060606) (lf 35738356228145) (lf 35738356228145)) (node (lf 136904835670185) (lf 7674701293364533772296) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227955) (lf 140749434224690) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 2483101701) (lf 2483101701)) (node (lf 1053936882281627786) (lf 1117002668415320136) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388921925) (lf 12885917760) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 6272631653468280750094) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1207006482449645572) (lf 1116999920575774750) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1089971177395601554) (lf 900803494800850968) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023623) (lf 105559559340096) (lf 2023623) (lf 2023623)) (node (lf 136905775456441) (lf 9002803831672416895012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31337759285257) (lf 1015843) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 11544100904) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241477) (lf 936823494652624904) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 936842186350624810) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981128999074) (lf 864777999537930270) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 17248559281) (lf 688174) (lf 17248559281) (lf 17248559281)) (node (lf 68726792478797) (lf 1153052355618258952) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162431) (lf 8707746009480191049784) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994343) (lf 1117024658647875696) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 13825114190) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 8707655914397899292686) (lf 1990771) (lf 1990771))) (node (node (lf 113810124972175) (lf 11543347235) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505339063) (lf 756691605259616286) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564270233) (lf 1117002666804346952) (lf 14564270233) (lf 14564270233)) (node (lf 8389615731) (lf 1153025969217847332) (lf 8389615731) (lf 8389615731))) (node (node (lf 10551960965571011592206) (lf 1080971125435793466) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211759) (lf 11274977320) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638257863) (lf 1153012773199069192) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 1153019372953288752) (lf 3424537) (lf 3424537))) (node (node (lf 26940786647049) (lf 1080956279210246184) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026930679425286276) (lf 927847081589604398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929871) (lf 792724797103849484) (lf 62129856929871) (lf 62129856929871)) (node (lf 3457353) (lf 936856480001851452) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205143286557491204) (lf 13087408224) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122169894) (lf 11543969816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434569) (lf 16107143280) (lf 62127843434569) (lf 62127843434569)) (node (lf 136355885498596) (lf 8707908115977032499214) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14027202705) (lf 13087014958) (lf 14027202705) (lf 14027202705)) (node (lf 66524816023607) (lf 10603823134) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 139646433230932) (lf 876645) (lf 876645)) (node (lf 141304358887615) (lf 6789194543922755797030) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 96114251527134608856891438) (lf 92365419872296) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 108807751488355205487820872) (lf 828737102253850632) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227943) (lf 8560172052492199690288) (lf 3227943) (lf 3227943))) (node (node (lf 101716168335497) (lf 12214992950) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 131948912312366) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735759) (lf 936849882931986444) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539291) (lf 8560172060188781084734) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1153049061915164752) (lf 1138823)) (node (lf 58827831861259) (lf 102264245846074) (lf 58827831861259) (lf 58827831861259)) (node (lf 119311039013001) (lf 12483035194) (lf 119311039013001) (lf 119311039013001)) (node (lf 13577312605488510795824) (lf 1062963868517138444) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7379454317793767399556) (lf 10940039198) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1466419) (lf 819738700165857304) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 864793389479493690) (lf 729159) (lf 729159)) (node (lf 17114783927) (lf 747687702123823140) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691241495) (lf 13825064995) (lf 3691241495) (lf 3691241495)) (node (lf 864792845495894168) (lf 864777998195752990) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7315726437) (lf 1071931485486940168) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 1153035864956862502) (lf 3252619) (lf 3252619))) (node (node (lf 1026915284114751620) (lf 837753103238774808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702576) (lf 1080973873275338824) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9150666052579047833768) (lf 8707745983091911983112) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506487) (lf 1153049059901898802) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 9664462924) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 13422559304) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419347153) (lf 7674584203072756809742) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 43432789794827) (lf 92363473403944) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772796967) (lf 927825094444171288) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 8855365002464456196160) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 7674674287159932289060) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330573028832560988168) (lf 17046683683) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12752216234) (lf 864783491727212584) (lf 12752216234) (lf 12752216234)) (node (lf 15906676901) (lf 738665109706276872) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 8707718980185845383210) (lf 3293453) (lf 3293453))) (node (node (lf 1384489) (lf 86871083057182) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 1015854) (lf 581699) (lf 581699)) (node (lf 110016824881924623630630988) (lf 792711602964119564) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440961) (lf 1153035866164822072) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 61027123601455) (lf 139647641436284) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405666967695) (lf 13825441870) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 1071934784022216718) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394321764490) (lf 1335342) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642841239) (lf 94568603975710) (lf 105015642841239) (lf 105015642841239)) (node (lf 614427) (lf 109959485063240) (lf 614427) (lf 614427)) (node (lf 68727329366077) (lf 1153029267752779812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572064459407374) (lf 107215269396544) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956079) (lf 11275305000) (lf 69823350956079) (lf 69823350956079)) (node (lf 16040911015) (lf 7674611221371986198536) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 1153022671488221232) (lf 3408159) (lf 3408159))) (node (node (lf 57727112224777) (lf 1409168) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 1116998268757737518) (lf 5302198343) (lf 5302198343)) (node (lf 69826572574767) (lf 936839987327189004) (lf 69826572574767) (lf 69826572574767)) (node (lf 3457359) (lf 1044949469739221052) (lf 3457359) (lf 3457359)))) (node (node (node (lf 84122371432583) (lf 878288798956634136) (lf 84122371432583) (lf 84122371432583)) (node (lf 62125695688745) (lf 864774695634190360) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 17046683772) (lf 62128917192781) (lf 62128917192781)) (node (lf 16645005540) (lf 1153051256509267982) (lf 16645005540) (lf 16645005540))) (node (node (lf 1812111379) (lf 13087244334) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023593) (lf 131951999451166) (lf 66524816023593) (lf 66524816023593)) (node (lf 942115) (lf 136347764326496) (lf 942115) (lf 942115)) (node (lf 140754603065534) (lf 1153018272770555942) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 1368227) (lf 131954482479180) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 11543347246) (lf 105015911309471) (lf 105015911309471)) (node (lf 108807751488355205487591464) (lf 8560117987306438590472) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244331) (lf 8560226095687728234544) (lf 3244331) (lf 3244331))) (node (node (lf 97318121808009) (lf 1179724) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 102266795671606) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317913796814) (lf 104457765879820) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3440993) (lf 1153049060707205182) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3211631) (lf 1153051262549065832) (lf 1204363)) (node (lf 10994736881380117200906) (lf 105562780565568) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560226109437932765320) (lf 139650460008506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303419363565) (lf 1062977062656868364) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2885787659) (lf 878301993499017246) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 837753101896597528) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778263) (lf 927843784262795322) (lf 778263) (lf 778263)) (node (lf 66528306077753) (lf 8707610890496253411364) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 1335392) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 86867861667870) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 6493893499862860808200) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 1153052357631524902) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952419553314) (lf 1116976280136253464) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575609) (lf 139649520484428) (lf 12953575609) (lf 12953575609)) (node (lf 7315742795) (lf 8781587002582412951560) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 1044936275599523896) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907620) (lf 113259362123854) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12248998395249496195084) (lf 139651399532616) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 141303419314353) (lf 7674593210272011567118) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9961448981879698046982) (lf 92369916264488) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123407855654) (lf 83571205996568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385241) (lf 105561438453824) (lf 5973385241) (lf 5973385241)) (node (lf 136904835801273) (lf 1153022670682914852) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877001) (lf 878307492667850806) (lf 14563877001) (lf 14563877001)) (node (lf 1423205656265465914) (lf 92365419561000) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 9003074085041038983332) (lf 8560027915313891016712) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244303) (lf 8781532978078582079530) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241189) (lf 92368640786472) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 100061195714606) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507057873069) (lf 107756703088652) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178821) (lf 1153051259327840312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 711652309108768792) (lf 61026049810471) (lf 61026049810471)) (node (lf 130855844044942) (lf 16643981396) (lf 130855844044942) (lf 130855844044942)) (node (lf 66528306159701) (lf 8707745986390446866446) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 97316511015049) (lf 102259078152238) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653869361651925158) (lf 864777994169073694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 136347495694412) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 1153035864822644772) (lf 2089087) (lf 2089087))) (node (node (lf 1302673) (lf 107215269625920) (lf 1302673) (lf 1302673)) (node (lf 69823216705591) (lf 864783492532666408) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 7010555456314998652936) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1044931877553012784) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999369) (lf 100065222246446) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 109957605818414) (lf 13893181639) (lf 13893181639)) (node (lf 69826438094895) (lf 855780690384781324) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375445) (lf 1062977062656868412) (lf 3375445) (lf 3375445)))) (node (node (node (lf 84122371432581) (lf 878301993096364056) (lf 84122371432581) (lf 84122371432581)) (node (lf 11216124835161333678120) (lf 100065759117336) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 114912858284177) (lf 864791190456238134) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121147495) (lf 140748897206292) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242404392) (lf 6863008537417445982238) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1990885) (lf 17180549180) (lf 1990885) (lf 1990885)) (node (lf 141304358969537) (lf 9002839861568947552294) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1315073083908046852) (lf 131954482479188) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 864796144299327646) (lf 13423181896) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 136904835915945) (lf 1153022668803866632) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522863) (lf 8707908134668730171440) (lf 3522863) (lf 3522863))) (node (node (lf 128104447385737) (lf 16107307120) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754491495030974873608) (lf 113261912113206) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1974385) (lf 129749620326412) (lf 1974385) (lf 1974385)) (node (lf 3539297) (lf 8560226106682844512324) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 8707908145663846449220) (lf 90119)) (node (lf 6789194545579406164104) (lf 100065222426678) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614601) (lf 12214829110) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856913457) (lf 140750239547404) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 110511187435657) (lf 107212585041944) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751766673) (lf 113259898847256) (lf 106114751766673) (lf 106114751766673)) (node (lf 131955422773392) (lf 927841584031563830) (lf 131955422773392) (lf 131955422773392)) (node (lf 8523800631) (lf 140751447654420) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981044251920580612) (lf 13087752250) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107875993) (lf 837756397747126302) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892515) (lf 828737101985054728) (lf 1892515) (lf 1892515)) (node (lf 1157564758855909568) (lf 7231979452087373643814) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 95119098552453) (lf 131954482577520) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 16107536496) (lf 1581121) (lf 1581121)) (node (lf 136905372803273) (lf 1062924286098374664) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326257) (lf 1153052358302613552) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3457393) (lf 1153055660998295662) (lf 1089541)) (node (lf 129205167022219) (lf 927851484065415240) (lf 129205167022219) (lf 129205167022219)) (node (lf 5167996939) (lf 12885688384) (lf 5167996939) (lf 5167996939)) (node (lf 132507192074417) (lf 140753863868428) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1207006482449645572) (lf 107212987596830) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 133603213598867) (lf 864774699660869656) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777863) (lf 1144016568389992506) (lf 1777863) (lf 1777863)) (node (lf 136905775554793) (lf 7231916400593078714404) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 16107724912) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232307) (lf 1116979577060327454) (lf 67624059232307) (lf 67624059232307)) (node (lf 6778560549) (lf 8707502788712033533960) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 1153018273038991402) (lf 3227913) (lf 3227913))) (node (node (lf 127005875314855) (lf 10604380190) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953526449) (lf 13422362670) (lf 12953526449) (lf 12953526449)) (node (lf 16040943787) (lf 1153049057083326472) (lf 16040943787) (lf 16040943787)) (node (lf 3244349) (lf 8707718987882426777656) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 34637904994347) (lf 136349106503776) (lf 34637904994347) (lf 34637904994347)) (node (lf 61028331806735) (lf 16643981388) (lf 61028331806735) (lf 61028331806735)) (node (lf 8892402629997261095088) (lf 7231916388498450808846) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81605370723245044522893318) (lf 1409059) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 101717107957927) (lf 6715371534432717832222) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 1116998269026631744) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302006923448) (lf 7231979450987862016036) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3959676955) (lf 107214598537270) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244527) (lf 105564391079976) (lf 35738356244527) (lf 35738356244527)) (node (lf 6912794663) (lf 6789149491433807593480) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 1153051258388316202) (lf 3293461) (lf 3293461))) (node (node (lf 57728185999399) (lf 92368641032232) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 102261024309294) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957302050988) (lf 1044925280483049484) (lf 131957302050988) (lf 131957302050988)) (node (lf 3342661) (lf 1044939574134423612) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852209157) (lf 1335440) (lf 40133852209157) (lf 40133852209157)) (node (lf 61027123585063) (lf 756688306724732952) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750412365) (lf 1015904) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724918087124272316500) (lf 8781587005880947834894) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11879456905) (lf 109964249595950) (lf 11879456905) (lf 11879456905)) (node (lf 1515577) (lf 102265185058846) (lf 1515577) (lf 1515577)) (node (lf 193520556818520) (lf 1144027563506270286) (lf 193520556818520) (lf 193520556818520)) (node (lf 115457101795695841518534718) (lf 1153051257985663012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12953264273) (lf 109964249694280) (lf 12953264273) (lf 12953264273)) (node (lf 69823216672815) (lf 8855337967672552390696) (lf 69823216672815) (lf 69823216672815)) (node (lf 66528037642313) (lf 8781442887394336833544) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 8560145030894435418160) (lf 3326245) (lf 3326245))) (node (node (lf 101716705222823) (lf 136349106503726) (lf 101716705222823) (lf 101716705222823)) (node (lf 1646665) (lf 113256140750894) (lf 1646665) (lf 1646665)) (node (lf 132507192090831) (lf 1071953475719790604) (lf 132507192090831) (lf 132507192090831)) (node (lf 3490135) (lf 140753326932028) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1153052359644790852) (lf 1138821)) (node (lf 8560118009301034123400) (lf 100065222819894) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502109321) (lf 12482871354) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722499121) (lf 1098986069003108364) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7379454313395251101828) (lf 878294296917508126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132503030800529) (lf 136349643374616) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544308436063486623812) (lf 100062001266742) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783987) (lf 6272640672762163413028) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080579607) (lf 13087801408) (lf 2080579607) (lf 2080579607)) (node (lf 136902151184553) (lf 864777995511398430) (lf 136902151184553) (lf 136902151184553)) (node (lf 1597603) (lf 936823494652559368) (lf 1597603) (lf 1597603)) (node (lf 3195139) (lf 1153029267886997542) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284316102818) (lf 83572547764248) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738222010417) (lf 100067101474870) (lf 35738222010417) (lf 35738222010417)) (node (lf 9150666052579048063176) (lf 8560145008904202862600) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309875) (lf 8707718984583891894322) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630585349) (lf 3228021) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 109960827469896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 139650862661696) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419347177) (lf 6493992582353198022670) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 147339658502148) (lf 89620801880094) (lf 147339658502148) (lf 147339658502148)) (node (lf 1089973376418857106) (lf 83569326784536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1630359) (lf 1080969471202000960) (lf 1630359) (lf 1630359)) (node (lf 141303956283625) (lf 1153018272636338212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 48932092846101) (lf 1335420) (lf 48932092846101) (lf 48932092846101)) (node (lf 105015911276715) (lf 94569274900520) (lf 105015911276715) (lf 105015911276715)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445)) (node (lf 3195149) (lf 1062942977796046890) (lf 3195149) (lf 3195149))) (node (node (lf 1035920284480454790) (lf 900806796556959774) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1153027620231119024) (lf 786478) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 68727060930661) (lf 1153055654153191432) (lf 68727060930661) (lf 68727060930661)) (node (lf 3350935) (lf 1153029269094957112) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 131951060025456) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 13825212494) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255348851) (lf 882783596854083598) (lf 8255348851) (lf 8255348851))) (node (node (lf 113810124955783) (lf 11544059980) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107859607) (lf 9371702681051725103134) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 1144024264971223112) (lf 16711884953) (lf 16711884953)) (node (lf 8389615723) (lf 7674728330355460833316) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551960982613777399830) (lf 900827140743299136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 11275075624) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638257831) (lf 6494019600652427411464) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 7010591507102250238000) (lf 3522841) (lf 3522841))) (node (node (lf 57727649128485) (lf 1116985076229275688) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026930679425286276) (lf 105558753935406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929839) (lf 91263491948556) (lf 62129856929839) (lf 62129856929839)) (node (lf 3375437) (lf 1044942872669356092) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740205152082650513412) (lf 131954482741360) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122169870) (lf 927836091439497240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 139654083887216) (lf 62128917192783) (lf 62128917192783)) (node (lf 16645005554) (lf 8781695092272004923406) (lf 16645005554) (lf 16645005554))) (node (node (lf 936845489248256136) (lf 131954482479150) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339772715033) (lf 113260301500446) (lf 31339772715033) (lf 31339772715033)) (node (lf 942181) (lf 1117024657037197408) (lf 942181) (lf 942181)) (node (lf 140204310388927) (lf 7231916401692590342182) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 352291) (lf 113262784528460) (lf 352291) (lf 352291)) (node (lf 106115691405495) (lf 1080956277062631464) (lf 106115691405495) (lf 106115691405495)) (node (lf 108807751488355205487820840) (lf 7010591485112017682440) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309863) (lf 8707746005082144538672) (lf 3309863) (lf 3309863))) (node (node (lf 128105521160359) (lf 12483428410) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 136347495694382) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485263) (lf 1062950674377408524) (lf 140203773485263) (lf 140203773485263)) (node (lf 3318163) (lf 8560226103384309628990) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1153051260938453072) (lf 1204359)) (node (lf 10994520702000933650442) (lf 1080966174814896186) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128107132035209) (lf 131953878499386) (lf 128107132035209) (lf 128107132035209)) (node (lf 13577312605488242360368) (lf 1071971067906097164) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (node (lf 11289668611578869858322) (lf 819738701508034584) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974937) (lf 900822186498523194) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 7231871364596804927524) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 13825065027) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780440) (lf 900806791993557022) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852597349) (lf 140746615259144) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 1153049059096592422) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 83572548010008) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 113261241024588) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9150666052578913616040) (lf 1153029265873731592) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522871) (lf 1153051258925187122) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 131951059927116) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 131954818023496) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419347121) (lf 8707601871202370748430) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 25840603750407) (lf 11275624488) (lf 25840603750407) (lf 25840603750407)) (node (lf 34638441930791) (lf 83569326850072) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288981) (lf 927847084676726848) (lf 6510288981) (lf 6510288981)) (node (lf 141303956185305) (lf 8560118002699601379364) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416393367) (lf 17046986878) (lf 12416393367) (lf 12416393367)) (node (lf 12550815914) (lf 900812289283047464) (lf 12550815914) (lf 12550815914)) (node (lf 16443547845) (lf 7010501413119470108680) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 1153025969620500522) (lf 3326221) (lf 3326221))) (node (node (lf 26940786663461) (lf 1116979578671136798) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 17046683694) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 882783596853706764) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 8707908139066776682552) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 6198817661073102192664) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405532684431) (lf 139651802185806) (lf 131405532684431) (lf 131405532684431)) (node (lf 135256306770098) (lf 140747018305550) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 927828394321764486) (lf 548910) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802505322675) (lf 10603577374) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007643) (lf 1144024264971386952) (lf 1007643) (lf 1007643)) (node (lf 1711436586065756268) (lf 8560226089090658467876) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819095695) (lf 1080971125838446656) (lf 12819095695) (lf 12819095695)) (node (lf 69823350956063) (lf 819747497601056808) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577781927) (lf 8560054936911655288840) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 855780690384879664) (lf 3473695) (lf 3473695))) (node (node (lf 31339370061833) (lf 109962706681928) (lf 31339370061833) (lf 31339370061833)) (node (lf 6912860231) (lf 105561438289966) (lf 6912860231) (lf 6912860231)) (node (lf 62129856700463) (lf 1062940778772611084) (lf 62129856700463) (lf 62129856700463)) (node (lf 3490127) (lf 1062963868517138492) (lf 3490127) (lf 3490127)))) (node (node (node (lf 92918464454791) (lf 107212584632344) (lf 92918464454791) (lf 92918464454791)) (node (lf 62126769446959) (lf 83568521232408) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 7084387493895012302902) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 1153052356020912142) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 139651063988270) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 136350046027806) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 1144050653250650208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153061708850118846) (lf 828753594928267302) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1400995) (lf 13087244364) (lf 1400995) (lf 1400995)) (node (lf 140200551866551) (lf 12215222326) (lf 140200551866551) (lf 140200551866551)) (node (lf 108807751488355205353373736) (lf 8707691939896383438856) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309867) (lf 8707800048277673082928) (lf 3309867) (lf 3309867))) (node (node (lf 128104984289445) (lf 13825605710) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 105565330604086) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144046262788374734) (lf 107756703416332) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3473761) (lf 9003074061943710777406) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1153052362060709992) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 105562780729408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262138234951729288) (lf 109964048269376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192107217) (lf 140753058463756) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2885804043) (lf 878304192522305566) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319406406267060242) (lf 864774696439644184) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 974919) (lf 102261024522298) (lf 974919) (lf 974919)) (node (lf 13872496543863466164312) (lf 1153012775078117412) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671546515) (lf 786499) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399027) (lf 86869740716062) (lf 34638710399027) (lf 34638710399027)) (node (lf 7315693637) (lf 6789041405042750504968) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 1153055656166457382) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 1143997877900525592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744825) (lf 131952938975328) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315742763) (lf 9002947931467330224136) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 1062950674377441336) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 129754184655018) (lf 1080977169931173966) (lf 129754184655018) (lf 129754184655018)) (node (lf 12249124497688531386380) (lf 13825065036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789224625) (lf 8707610878401625505806) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961593097067773902854) (lf 92365419733032) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93696104730989123407855638) (lf 1143997876692320280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 1080969471202164800) (lf 6510288969) (lf 6510288969)) (node (lf 9445854497302812360920) (lf 936838887815741476) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14564139161) (lf 900827140072210486) (lf 14564139161) (lf 14564139161)) (node (lf 173731159187514) (lf 1080956277062221864) (lf 173731159187514) (lf 173731159187514)) (node (lf 1892455) (lf 8707601867903835865096) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 1153029268155433002) (lf 3293455) (lf 3293455))) (node (node (lf 31339370061863) (lf 11275468840) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412128261) (lf 100062001020974) (lf 46734412128261) (lf 46734412128261)) (node (lf 132507057823917) (lf 747687700647411724) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195205) (lf 1153052358839484472) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 13086605347) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743823) (lf 711652310450946072) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071971074416623758) (lf 1015892) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727329415253) (lf 8781532962685419290638) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114908697059465) (lf 107214866432046) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 86866519244830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1040479) (lf 8322285644) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 8707908128071660404772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1581215) (lf 1144021520621748288) (lf 1581215) (lf 1581215)) (node (lf 34638576082975) (lf 7600923341861002149928) (lf 34638576082975) (lf 34638576082975)) (node (lf 66528037642343) (lf 7231916385199915925512) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 1062946276330930224) (lf 3195173) (lf 3195173))) (node (node (lf 97318121824421) (lf 102264245534766) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503794375) (lf 1117002666804314158) (lf 15503794375) (lf 15503794375)) (node (lf 110621361578709332567834702) (lf 882802288551657484) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3391829) (lf 1071984262045827132) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92918464454789) (lf 878307490654584856) (lf 92918464454789) (lf 92918464454789)) (node (lf 1369155862660497448) (lf 102264782405656) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 132505178595473) (lf 9150449851752004452406) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147447) (lf 936845484885409812) (lf 8121147447) (lf 8121147447))) (node (node (lf 11946606739) (lf 13087719478) (lf 11946606739) (lf 11946606739)) (node (lf 11511308765289750265880) (lf 7084369466302363254814) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876163) (lf 17180647484) (lf 1876163) (lf 1876163)) (node (lf 141304358904001) (lf 1153022670817132582) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1315106069458231330) (lf 13087244372) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1144019871287689398) (lf 1409100) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 132506789388457) (lf 855758700152324104) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178801) (lf 8781695110963702595632) (lf 3178801) (lf 3178801))) (node (node (lf 101716705222793) (lf 16644178040) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877768) (lf 12214501430) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129856946281) (lf 130849266171916) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162467) (lf 8707800059272789360708) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155659) (lf 3178857) (lf 1153049061109858372) (lf 155659)) (node (lf 8560118009301034123428) (lf 927841588460765238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035269) (lf 139650191573046) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856716849) (lf 936856480001851404) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 110512261177481) (lf 1080971123154092056) (lf 110512261177481) (lf 110512261177481)) (node (lf 132504104607917) (lf 10201235480) (lf 132504104607917) (lf 132504104607917)) (node (lf 131955422724240) (lf 100062001201206) (lf 131955422724240) (lf 131955422724240)) (node (lf 7986798647) (lf 140753058463764) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243039678052057092) (lf 12885426211) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136901614297257) (lf 837756398552432670) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990891) (lf 74770817318920) (lf 1990891) (lf 1990891)) (node (lf 141303889133760) (lf 1153025969352065062) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 125905692598437) (lf 1144046259834699888) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356260921) (lf 16644407416) (lf 35738356260921) (lf 35738356260921)) (node (lf 136905372803241) (lf 140746615652360) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162419) (lf 1153055656837546032) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 109960827240520) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214667) (lf 131954281152576) (lf 5302214667) (lf 5302214667)) (node (lf 141303419363537) (lf 936826793187508238) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1207006482449645572) (lf 107212987695134) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 837769598262853778) (lf 9371810764144247308312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023641) (lf 900825483691229248) (lf 2023641) (lf 2023641)) (node (lf 136905775554745) (lf 7674638258362913259556) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6715326495144419672198) (lf 16644333688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 86869740879902) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906709733) (lf 8781289765007005958152) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 8707664936990316838954) (lf 3293449) (lf 3293449))) (node (node (lf 127005875298439) (lf 819742003264143390) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197695665) (lf 622638) (lf 141300197695665) (lf 141300197695665)) (node (lf 130857723322538) (lf 8781713103371979554824) (lf 130857723322538) (lf 130857723322538)) (node (lf 3277117) (lf 8781505964177399201848) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349391) (lf 9664692320) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 1015884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464107209818288) (lf 7674638246268285353998) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 113809185431691) (lf 1409187) (lf 113809185431691) (lf 113809185431691)) (node (lf 101717107957911) (lf 7084306415907579953182) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901657) (lf 9372062987713613070400) (lf 8120901657) (lf 8120901657)) (node (lf 9445854496202495295672) (lf 7674701308757696561188) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10404224882845061103626) (lf 1144021519950659638) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244511) (lf 11274911784) (lf 35738356244511) (lf 35738356244511)) (node (lf 16040927463) (lf 747672308961034248) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 1153052357899960362) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241161) (lf 927833891879370792) (lf 57727112241161) (lf 57727112241161)) (node (lf 125357748953282) (lf 1144016568389681198) (lf 125357748953282) (lf 125357748953282)) (node (lf 131957302001836) (lf 1062939679260966924) (lf 131957302001836) (lf 131957302001836)) (node (lf 3162439) (lf 1062953972912341052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926082057) (lf 1179715) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 756688308603781144) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 17046683744) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724936101522781798484) (lf 9002947934765865107470) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14026940553) (lf 13086851118) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558569) (lf 105563719991326) (lf 35737953558569) (lf 35737953558569)) (node (lf 193520556818512) (lf 1144027563506499662) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358953199) (lf 1153052357497307172) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 105563720712336) (lf 109964249792584) (lf 105563720712336) (lf 105563720712336)) (node (lf 69823216672799) (lf 92365419806760) (lf 69823216672799) (lf 69823216672799)) (node (lf 66528037642281) (lf 1153018270757289992) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 8707718983484380266544) (lf 3162407) (lf 3162407))) (node (node (lf 97318121824393) (lf 9664692270) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 6443139118) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735783) (lf 140749299908620) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359067) (lf 140753461166140) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1153055658179723332) (lf 1204357)) (node (lf 8560118009301034107016) (lf 1144014370574942262) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595131529) (lf 113262180548666) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454063665) (lf 140750642249740) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7379454317793297612932) (lf 107212987285534) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080969475564863632) (lf 10201563160) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544182333624451366932) (lf 1116992771199860790) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577880247) (lf 6494001601647080685604) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 13423370312) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184537) (lf 864777996316704798) (lf 136902151184537) (lf 136902151184537)) (node (lf 8929278100447367282850) (lf 1044909887320064008) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 8560226090190170095654) (lf 3219847) (lf 3219847))) (node (node (lf 8412490009117514285188) (lf 10201727000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 105564659613760) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9150666052579048063144) (lf 7674728314962298044424) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359031) (lf 1153025970157371442) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 1144024266179592264) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710733) (lf 13422395464) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057856721) (lf 7010501416418004992014) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 107212987924510) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 1116976278525280280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023575) (lf 105561438388288) (lf 2023575) (lf 2023575)) (node (lf 141303956283577) (lf 8707664933691781955620) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330573011789929414664) (lf 1015875) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104466155454634) (lf 11274666024) (lf 104466155454634) (lf 104466155454634)) (node (lf 16443613413) (lf 6493992579054663139336) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 1071950177185005610) (lf 3244301) (lf 3244301))) (node (node (lf 8486322021408760414342) (lf 86871082893342) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1597507) (lf 16107044910) (lf 1597507) (lf 1597507)) (node (lf 68727060930637) (lf 738668406630367244) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375425) (lf 8707800052675719594040) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 136349106536568) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 131955220676686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 1044913185855340558) (lf 7852679219) (lf 7852679219))) (node (node (lf 711647915559436422) (lf 131952938975299) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802102669479) (lf 11544018974) (lf 135802102669479) (lf 135802102669479)) (node (lf 679963) (lf 109957605916744) (lf 679963) (lf 679963)) (node (lf 8389615675) (lf 8707745998485074772004) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613777399822) (lf 107215269232704) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956087) (lf 131952670539816) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577847527) (lf 6789167505832317108232) (lf 16577847527) (lf 16577847527)) (node (lf 3293467) (lf 8560118009296671146032) (lf 3293467) (lf 3293467))) (node (node (lf 31338833158153) (lf 92368641425448) (lf 31338833158153) (lf 31338833158153)) (node (lf 125357547602052) (lf 105559559241774) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856897071) (lf 855775192826560524) (lf 62129856897071) (lf 62129856897071)) (node (lf 3391821) (lf 1062957271447273532) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205152083657170950) (lf 13087408252) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1450033) (lf 94568201322520) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 16644014200) (lf 53331750395977) (lf 53331750395977)) (node (lf 136355885498596) (lf 1153049057485979662) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1204243) (lf 136352529055790) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 10603888670) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 131949717749856) (lf 876647) (lf 876647)) (node (lf 140754603131118) (lf 8560081975002093977638) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 417827) (lf 13086916684) (lf 417827) (lf 417827)) (node (lf 140200686117051) (lf 1144006672785342504) (lf 140200686117051) (lf 140200686117051)) (node (lf 108807456308923179341512744) (lf 7231952413996934955016) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162411) (lf 8781532981377116962864) (lf 3162411) (lf 3162411))) (node (node (lf 128104447402121) (lf 12886081600) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 8322285614) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452495) (lf 1098979471933243404) (lf 140203773452495) (lf 140203773452495)) (node (lf 3375457) (lf 8707800055974254477374) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1153052360450097232) (lf 1335431)) (node (lf 10994736881380318601250) (lf 1144016569598197818) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8560262142083443769540) (lf 136351925076026) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13577312604388730732592) (lf 1098992666072973324) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 11289920815357227327522) (lf 819738703387082776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 729111) (lf 9150485882748046737466) (lf 729111) (lf 729111)) (node (lf 9372063017957968363702) (lf 7674593222366639472676) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671562903) (lf 13826023502) (lf 10671562903) (lf 10671562903)) (node (lf 1116994424628641944) (lf 900806793335734302) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7047258181) (lf 6051171642093026263048) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 8781713119864653971494) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 83572548173848) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187618913452080) (lf 11543511116) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925227) (lf 8560226073697495678984) (lf 1925227) (lf 1925227)) (node (lf 3178809) (lf 855785088431390776) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 136349106503756) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 136352864600136) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057660081) (lf 8781388847497343172622) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 43432789794823) (lf 107213658619944) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638307680295) (lf 1080947480969609240) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 9371873836529263165504) (lf 5973385289) (lf 5973385289)) (node (lf 141303956185273) (lf 8707691955289546227748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462601) (lf 17046683715) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311931) (lf 92364077383720) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547813) (lf 7231862342004387381256) (lf 16443547813) (lf 16443547813)) (node (lf 3162383) (lf 7674728333653995716650) (lf 3162383) (lf 3162383))) (node (node (lf 31338833174565) (lf 86871083286558) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 864791188308672558) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144652) (lf 936826793187459084) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522881) (lf 9003056044246666379320) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (node (lf 34637770743847) (lf 86871619387416) (lf 34637770743847) (lf 34637770743847)) (node (lf 130855844044998) (lf 786516) (lf 130855844044998) (lf 130855844044998)) (node (lf 2007157) (lf 7231979438893234110478) (lf 2007157) (lf 2007157))) (node (node (lf 927828394254614662) (lf 1597486) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 100617327796375) (lf 819741997224280094) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844098957338) (lf 9150666034429723279432) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1711436586065756220) (lf 8707800041680603316260) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 104464276177038) (lf 1116998268757737507) (lf 104464276177038) (lf 104464276177038)) (node (lf 34638576148527) (lf 9371765736944066543656) (lf 34638576148527) (lf 34638576148527)) (node (lf 15503777959) (lf 6789194527430081380360) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 882802288551755824) (lf 3490079) (lf 3490079))) (node (node (lf 57728186064937) (lf 11543904332) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302181895) (lf 1144019866924613678) (lf 5302181895) (lf 5302181895)) (node (lf 69826438324303) (lf 140748628738060) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539279) (lf 1071971067906097212) (lf 3539279) (lf 3539279)))) (node (node (node (lf 110510650499207) (lf 10939990040) (lf 110510650499207) (lf 110510650499207)) (node (lf 62126769446953) (lf 83569326538776) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716465226540220488) (lf 864791189114060854) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8121147507) (lf 792723697592205332) (lf 8121147507) (lf 8121147507))) (node (node (lf 1812127763) (lf 12214255651) (lf 1812127763) (lf 1812127763)) (node (lf 66524279021593) (lf 10604216350) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 936823494854443016) (lf 1892581) (lf 1892581)) (node (lf 140204243271870) (lf 7674674288259443916838) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1466531) (lf 139651063988300) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 12483657786) (lf 140200551866527) (lf 140200551866527)) (node (lf 132506789404841) (lf 8781478916191355863048) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326251) (lf 9002947953457562779696) (lf 3326251) (lf 3326251))) (node (node (lf 101716168319113) (lf 1179732) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 109963377180726) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1144046262788341966) (lf 114354578489356) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3490145) (lf 1153051259730493502) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597579) (lf 3342703) (lf 1153055660595642472) (lf 1597579)) (node (lf 102815948431499) (lf 1116998270368809024) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 12885524544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507192107185) (lf 1071986461069115404) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5033517067) (lf 878307491057238046) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 7600923333064909127704) (lf 102816619585683) (lf 102816619585683)) (node (lf 581655) (lf 1080966172667281466) (lf 581655) (lf 581655)) (node (lf 13872496543863466033208) (lf 6789194542823244169252) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12282159251) (lf 1597536) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399019) (lf 927828391100006430) (lf 34638710399019) (lf 34638710399019)) (node (lf 7315693605) (lf 639585917903945736) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 792726996932493354) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 756691608480841758) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575601) (lf 12214255662) (lf 12953575601) (lf 12953575601)) (node (lf 7449960491) (lf 1153035862943596552) (lf 7449960491) (lf 7449960491)) (node (lf 3506491) (lf 140749836877880) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 129753983303844) (lf 1117005966950203470) (lf 129753983303844) (lf 129753983303844)) (node (lf 12249124496039062568972) (lf 688204) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419117745) (lf 6494019603950962294798) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9961593105863866925062) (lf 107213658783784) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93696104703966975552176150) (lf 1143997876692549656) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120967257) (lf 1116998268757999680) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812360888) (lf 1044925280483246116) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 972878684850667656) (lf 107214598144054) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 173731159212093) (lf 1144006672784932904) (lf 173731159212093) (lf 173731159212093)) (node (lf 7449944167) (lf 8781388844198808289288) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 8560226092389193351210) (lf 3178773) (lf 3178773))) (node (node (lf 26940786663433) (lf 819747500822282280) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926090784102505085681668) (lf 1144014369366392878) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131957302051044) (lf 792723697592205324) (lf 131957302051044) (lf 131957302051044)) (node (lf 3227973) (lf 1153055657374416952) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 107214597963811) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585067) (lf 711652312329994264) (lf 61027123585067) (lf 61027123585067)) (node (lf 130855776862350) (lf 17046683732) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727597867093) (lf 1153029266276384782) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11879456911) (lf 105557411610659) (lf 11879456911) (lf 11879456911)) (node (lf 9076626847213796245654) (lf 86867861422110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778271) (lf 139646433230924) (lf 778271) (lf 778271)) (node (lf 14093884496544902398014) (lf 1153049058962374692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253521) (lf 109956263641123) (lf 1253521) (lf 1253521)) (node (lf 69823216705583) (lf 864783493874843688) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243913) (lf 7674638242969750470664) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227941) (lf 1071953475719888944) (lf 3227941) (lf 3227941))) (node (node (lf 101716168335525) (lf 9664364590) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 113254932774958) (lf 13490512007) (lf 13490512007)) (node (lf 110621361578709332567834670) (lf 936845484885409804) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3473749) (lf 140753058463804) (lf 3473749) (lf 3473749)))) (node (node (node (lf 110510650499205) (lf 900827138058944536) (lf 110510650499205) (lf 110510650499205)) (node (lf 106114751766697) (lf 105563317338136) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178546321) (lf 864791192335286326) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800691) (lf 140749299908628) (lf 8523800691) (lf 8523800691))) (node (node (lf 46730922074131) (lf 12482723875) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288719529) (lf 819742000042917918) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 639585914816921608) (lf 1925351) (lf 1925351)) (node (lf 141303956250817) (lf 936839987327369254) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10773348921001831055364) (lf 139651063988308) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1144019871287689374) (lf 13825835086) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 136904835899593) (lf 882780298319200264) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211569) (lf 1153049059767681072) (lf 3211569) (lf 3211569))) (node (node (lf 128105521225897) (lf 1179772) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485861384) (lf 12214599734) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856946257) (lf 17180360716) (lf 62129856946257) (lf 62129856946257)) (node (lf 3195235) (lf 8781587035567761784900) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p28060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x362c325831f0a1e168c6a950df83ae2d2a86ed0bb21b714cc86cc1710321435e2a681af0b1e017402f86b50d5212c286ac48b079e363a869c09b02da1e84385876f0432165c2cf8d9b0c3616fa85dd0a52175434637585f0a177062c6af8d81071a42cc6ce8d991a1a363c85d8d2aa19f151c2c850cd8a8e163a865c7c1103a20ba85dc43700660ec4369851b09160cfc1e290670f4942de41f87a0820b03d4327816f0f761f0438587150f0e1d0c41782990cca0bbc08250b3a17642cc85b82351a1a36648528d8f086e2e9a864c0590359431e39690c590821dfa861cd9b1a4602842fb50c18316357c0b884ff0aa608bc6cd80a104aa348a85dd0b3216e14dc11a81712176064285fc1ab217b15346cb50bb9a1a36640c58d5f007e363c21b8b4704e242e64f98163183d42de29b90b582e20632859cd530a6e05c46c090b306360c846b48b73001e0642858cd530316357c2ca82472162016469150b39aa614dc0b88191001642bc858cd530316357c0b88595049206b42a98d9aa15f3434012809b02da2cb4856c76f0e1642ae39580a28e371c6c40b50a9907e1d9a853d085043542960b8803f0a720642851c54721431ab42c7506b8c36367a3b5c7130ed5171e0b881930a72363c2998d990316357c686843720d6171a402c4f50e36201284fc5fb213b17c484dc6eb1b3d42666a98d5f0b2a09141688d8aa12f1d9c41f877c834f143c01181a70a1e008c34a9095824a0b8283fc01b043e0ab2831c77d04f92e6e328866a971b1abc6cf4b2d9a1a026c10a48cd8ed208964208770831708940ee818a919707740b888cb031e13dc27c907e9197002c00681ad09fe08aa0c5cb8d1196363c0b8818d165a062a112c2251b010a5607a82948e8b095c5cd8d52844b2e346a488cd1aa61d146ce8225171a1d146ce853702e200340c9422582e214dc11585a304492e6e132826320c523365c688cd1ae22e6c6c583871a9205ac12b831f1a1a420e04d8339042a42143d04b9b971a420c6cc8b9b0e8a367429b8b8d212705c40c94225832636640b8800d007e08ac6868d8f0b4a10dc1128d9a973700fc5cd8d0ca12318d46cf508f8f0e20fc3cb50839a921d146ce8d9f0a6e05ac5c68171074218d42e085970b42168c6cd8d530a86096c8418d23013a08643b8870f0ed241740d9818ca11b4214395508b8dd61c12844c3b5007e14e41e6504d865a17da3a2cd2b171a05c43a2848b1b1e00fc8264745971a2e0238cc7190e89421e0b8852d0319421641f876ea107037c14750818ed221043c4507f835a004c1154b9b9b1e10dc5be4b8d846e08c46cc8d811a1a354c5c68b9b1b1e41f629c906ea0f7194433850798b7202ac83bc81520eb1fb4399506f876a0f3a834c72f20cf20cc3df4b9b9a1a00cc11b8d99086e14741d88d810462354c5c6859d02e22e6c0c885371b3a1b4c2dc88130e261efc1e2848b1a552e6e6868033046e366421b82311aa6026c0b881b303ba07d41408d491b2e15045cd870b20d12e6e6cc8d0d0a3a0ec404d859d02da36043b3876f0ffa417410c821b09ea348c12b831b0642192c6c58d69055a00545cac01b171f05540674b8d813616740b68171001e009401f8d8f1a560ec428e843701561cac397870b0e261dbc3df821b078a0c6c190848b1ad236745b9c651055923360f881711196363c466818d165b34ac6868025001a0ec40b884f90a2214cc29b8d991b3a10dc24583c50f7e1c4c397822b1aa62b4604d80aa919b07c40b8818a919705c401f8539031d08965b988cd04b6099c6a98d23044a028411342258b4a366c2d18d990b2e08945b98ad1171e352483382651abe362c1968d6911962e341ba906f1736016c2ed84571729232e46582b3032e35c459681f103fe34e46cb851f0bfa16dc0be9073902641c6419875ea0df0dcc06f80ce971f16945b98ad1044a366c2d18d990b2e13fc4668059036206b48378d8b04a6357c0ee81e91a72365c28f85fd0a7e16dc5cc8811051a0a2c38580d1171e206422183530bb941be02c82c906da0dcc6c08d71171e033c1c680df1abd2b466cd8d2308b609a45ca8d8b0bb602e45cd837715a141b628f8035030541ae05088cd032613e411550698e5602aa400c713100213d2833cd49119a09bc5b9859520cb093412790639a46366c05090618b4a08aa2e3c26f01da275a2e2c5c509f2171a82ec16d009609640ce40d590a21d42069c0d3002603526c8d05d203d343e6c88da1086e343a82fc0470a82067282ed0230bfa409282dc58d03ea149c11f50598142168c1175057872a20e441d87b28f97209c3e545959a92357c1218d528b27165427b8592a0ab18fc14850538816100425850518b4a17ca827c32d055e141c11744218a82067a20dc421094a106a826c5390325412e265813ea0931fc42bac8470fb915ce2ba84e90ae51f5642387f08e3b1c743ea449b8942126c36f504787b611722fbc5a5045d17d62fb84ff0be941163a888510e8d410e36f90418eae1fe442c47d98f7a21043ec503f823a055a81ec5290b1940ee49489270a1d40e626382ef0d3d40de1a6902ea06b180c2ff8fdaa067136425a84e4a0632a3461482e9180540be089814ca05b366c6cc86011abd40ae26084e0a05305b412f831f042d409e0b4817e9a17409c018802b1a15409e6e080271a6d) (ReplayFast.packedGroup 6 0x6cc11e85c70ede1c2c3be827b0c0a366c2a985a1213d171e14a82130326354c0b681710c5a2cb46b4831b05a20a9c15480150a0206c214ac1931aa6062c33390991ad2171c363818b0326199c84c8d691aa60ac40b6879709e20a5c3c3870b052a36023cbc6c70316064c33390991ad20ac40788831030e084c0f18d9703be35c46a9816d0366343404d821b0ede1dcc38587130f2e1e2c17d82970d321a6c325866b1b391b1e0c58d5f01e2084c0ef87bf1ae11afe35f84a70d8d20c64188d80901720cc40546678426064c6a9818b1abe05c433348318316357c078821303be35c41c681931aa605c45bc88311ad20c845bb832f06da199c5b848318316357c0c98d531062362c1228b709063084c0c98d530316357c0b88b7105a2199e12482471b360e76691855305b701640d842138316357c07881b30326354c6a48595042607e46cb8541073a1c24385877d05b6366c302827c873b064c6a9859f1b360b6e6868d810326062c2ca8d5302da357c16d8d8b063e0e2484142db9a92084c16d866705860e723f5c31f1b011c260b687670ede067400282188427062c0c985951aa605b43f58b2d1062084c384483181e2064c0c585951a5635c40d98d5f1b023434017838d04f2431c051472d90821cb23f5c0f1031635c40c985950366357c3b7870b0efa36041c682788f7f0e346c047098326354c0b6864d8432026c686462d8326354c0b68b2d0b8f0c846c042db8326062c2ca8d531ad23604190833517410a563d0833884471c240044193832603c40c581710c9a35240f182230456168c2d2902d0c59088e2e38193832635c4078818b1abe08d46c0838d052a087c11180a11a46199c0768d4913b227bc0f1825104aa43046c58d9b213e27ec1d18648852b062c6af81931ae236041c682351b3203c414a8d4903c6365c30582db1a4603b44ec89fb13de094432483a31b150b6e0b882951a9203c40c58d5f032635c46c0838d046a36640f18d970c16061c0c2878905b619146138d9b175e094c6c583a31b3d0b6e02c85530b4a17dc0d882db0a1e0a8419847899a1a36641da8d8f086e244216dc0590aa606c42fb832d06da0b6448680fd00450a560c58d5f032635c46c0823501e2061c0b88195041a0a542d285f705b6092c6c5874d9b3e1c362a3862121a10b6e0c98d7101e2061c11a8d810316065410682950b4a151c6af838d02e2235c5d1850f0e1a35a41598b9f06da1a3c16d470d865a0a846c582b5173d0a560b5818b1abe0e346cc80f10366366c8168543049e09ec5d7877d0b0e1c2c3b38bb303361b4c1598d9d173635a20c9c171052a0c6c0c985a50e1a08ba3a0c7670e1f20fc3be82788e1b03c40ef8d490142199a2e3c00d0b8d08b63868008832703c40fc8d970316357c6cd8605052a0c6c0b8870f170a191429985a303260034116429581e2077c6a482950c9a1c3e11a870e852b0a546b480f103be352433385a501e207e46cb81df1a92062c6af8171014208ac2fb8235065a36046cc8d8b0c16092c1c48baf17460ea4324429581e2077c6a4864d046a1c3c14a86668e1f062c6af80f103f2365c6cc860b03be35246cd8645049e2eba333c18b1abe348c076824d13b10a5607881df1a920a5415b8d8b05620e766cf839d0dd605541c0464d8316357c0b8906516e118b63228b84852b18b407881df1a9205ac14a8d2a8c5b03c40d981df1a9207e46cb87890e1e1da43c3870b0e5605ac31682b10842000400280a31a1918b607881b303be35240fc8d970a821e1c38588070316357c0b8862d049a093c6918d9b1b0202842d2822b046a3664686860b0a2615b434c8d2b0f421cfc07a802f02060ce40948385062918b607881b303f2365c3c3870b0efa062c6af8b71046a3664305827c831b3664084c6d3067904164168833102503ce1d8852109160f12078d0b31b3a3604082862d001e009401f8d0d1b1e34ac07886d31b3214cc6c090b31b3a0414316800f004a343401f8d8f1a5603c46cf86d31b3235c40c58d5f02e20424325864f01e635a46c582ad0712063418d82350672354c85890d2821336048598d9d020a18b400780251a1a00fc6c78d2b01e2367c3698d990916062c6af8171031a08d46a990b102da434c3268d8b021235a407a8321020e0a6c39f883f0f0d19361c4831f067104268598d9d1b020414316800f004a343401f8d8f1a5603c43698d99046a42c46a98d7102e20b0c153831b215d03c624585211ae2062c6af817119f233dc078833f067a0e2418d8d8b01e620c407a8d6905860a9a079c1710c96193c6b482c3055503c6245852107621e9438987410f7e20b4083810907860f1433380f101e61314216864d09ae1fac38fc1330e3e1d32316d0db0c5942de375837c9063199c083871910612d2e3c588330ee5204686a86668f83166429f87c0832305c40c847c18b6a13d4408883f0ff9064629681908c5b42cc6ce8d811b321b4c3164715a16e1e1a316cd2b216636748528d8f09163172082d0b31b3a041429090a51b1d041685d90b31b3a062c6af8d9f21ba00fc6c78d2b0916437c6cb862d0316357c8598d9d21ba34ac01f8d8f0916437c6cb8d81076200940088d9f217614cc1c68171169606f46a490d70a9a16442c783e50d320f0c3df87c1020a1c4c38a8d690f4a20bc16883390cca)) (q (ReplayFast.packedGroup 6 0xcb46c58387067103ee050822a808304241628d490586362c14a829f05420ac407d8177079e354c6c0831b078a1d6c3af883f10661d9c3d280411b3a0f340c6c233031901060788d3902d20a8c6cb81bb0a82066c0cf8745008608cc10f87890046010429a8670878b03c469c8d2b006a05a41e243cf81e234e469580351b0205a40d0883f0eb60f160c183cf0a46365c1518d9c83431d9c3b781a0855b0ec421b83c4854714a415141e58fda1ccc05141099b0203c469c8d0d006207946cc81090cde36742918295063605a436982ac8f8342143ad466f82ee1944155440b8fda1f0a0f2c295063603ec0788d3902d2079411983331aa6343404d866f0816086c2cb859f1b3616fc385c4f721391a9629385be881703c469c80310ee61ddc41987ad0ebe205c1e78d9701f607fc6c0810902ee0aac328840b1b3919be1198d531a1a026c0788d39006205a4318861f1b2e366c1e7859f214e1d6a210d0a90eb50f3e07881931a710e660b48182855b060c3af88330f4a0cf20f2c10901f605dc15584fb0a0e42442e141099a560a5415280ef0042003c0848d9903ca3674153c52f0ce107960788d39006a05a429181830ec220743a182a7020d04260788d811a560a5418d8d3902d241b43af88330f4a07940848d9c83cb34ac07780fb02ee2e341568129062a0c5c1cc81e504fe362c6a483cd8e8a2dc2156c0f11a7205a48368761103a1d0c01a8102854f122c6c78531079d0a8e358866e852b03ec14a83a71b3d0a5615382c51a920b0c6c582b101f605dc0788d3902d20a8c1568b731b3a148c14a870b03050a5628380f11a7205a43ad883f0ece0a546cb8541037610840cd804b04ae348c3528d52852b140427d81ff052a18ec6cf42a3854e0b146a482c31b160ac40788d39001e008407782a31a5600d43e08d9d079a2e3433743cd81e234e40b484f90a2214a40c18d970eb615040dd883f0ece0f323e0c0f11a7200d40b4852303061d6c3b0883f103a1d9c3a181070916363c1e784f90a56365c2a081bb079b1f040cd82571aa50a9e07d817701e234e40b482a9054e13ec2858651001e03bc6ce8d2b0a4600d40c1875d0ec2210440e88090e86041c081848b0252363c18a8313079a1a640d981ff03ca0f946cb8d490a8215c20d0c257063e085c10a84ef000a06823e0c17701e234e40b4822f003602841578d230562012c0cf45c78bfa171a3d5c5fd0f81102e28084fb08160a5614a858e881703c469c85230bf618943188d9b1b321b4c2e342b78762122c1e140fb9abe03c469c80fb036a35240d982c502ee073485f40fb9abe03ec15b831b058a05dc0788d39081633dc0d481b103da154c6cb8d9b0a32181467c8d53065a36046c582530f5533e60788d3902d209242cf82170ee620cc3af870b02fd33de1628b2d82ee0054155440b86360b140bb85010ca206c46ce80591a462cb46a9832d1b02362c128840a965b03c469c852302d2091c04e82150ee620cc3af817c856f03ec1628177165a140415b81b0973717cc0a4844301892cb60bb82c5055120c636d837c902305dc27f85070362005415747eb9b36362c3dfc59f20511eae38783890f2f1d74862827a8f0f05dc009801b0362140415740fb9abe05dc6a480fb049a1654127824b1a46366c6c580a1209903ee07d8713907e1d6c387c0f11a7205a40bd80f11a721c2e0188d0c858f05a4291817c81f735246af82c701f51a96050822e8b8f16642da436b812e028a163c7ab0ede1d9c0bb80f11a7205a415882c70586066429e84e909de150c6c58001000a012c6cd8d2302fe08643ae8d5310821694050877f045e0c6c6c0838904f60dac2fd86db0be103ee6a48d5f02ee03ec15380f11a720c6c0b485c70c5b1dbc3b38217042a13bc002819c83030e2419c40fb8ede357c0bb80f11a7205a4007802101de34ac01a80fb0c5a0aa427d86511b3a148c0c08761103a1d0c35246c78da62042352c0f11a7200d486a81068ccf42dc6cf462d863603c469c8169042e171e6a9832d1b163604205c38917460ea46cf40fb81e234e469580350ede1d9c6a48d5f02d213ac277819d000a012c69180fb0636102c6a9832d1b1636041c481810b1b1d7c41987a50671102e0b4821481f703c469580fb003605dc15484fb0a02194c3288d9d0b1a36642058209165d16362cb859d045e354a205c597045e354c2cf8d9b0c3217cc22a84b10d7616348298d8f09162eaa200c5fb0b7d0b1e0788d3902d20ac41628d49036a066a109c09b01e234e46c5816904261fac10a42b7802a0a9a109c75b01e234e40188d8b02d21dcc389878b042635240c1817b09da144428f85230a3214940d981b5036e36646ce8d971b1e357c6b886b10c62164c2c78d810802102c28085050a920c7c25882c71ad20adc14b42c7858e03ec15542958d6e367a109c75b01e234e40188d8b0426365c14a8d6905af15340b980f11a7205a40c1817b0a22147c2918525036636646ce8d8f0ca20ed428785bb0b1e1644352905305ae01740d742958eb603c469c803102d20c9c0c184ed053603d469542138eb603c469c8031032705a428c81828317017c0d740f18316357c07881b30326354c0b6821303be35c414a8d81071a171c6c5831f165a1c3c3b745c78316357c078821303be35c46c0838d052a20c40f18d970326) (ReplayFast.packedGroup 6 0x20fc3b781830b3a3664835823901dd060e06280f11a72354c0bb81690436085c04e859521320e72077c0411ae203c469c80c51abe07242cb84eb09de16746cc85c109ee14bc2938d9d1b2e1a6c84f856c818b03c469c8d0d006203bc0c180c502d2063418d832d1aa605ec04d875b107e1dbc10d85970b3a167c6cc8d9b0c3e1c2c2e1418d81de1c3c3ad883f0ece084c6a9818d1b3d084e0778183018a05dc0788d3902d2089c114801b0142141c2d282af052a348c6cd82b11a92099c0258198831b060c1d080ef0e1e1d6c41f876f01e234e40b4818d0c52366c2cf870905ae352469182d10d8d06360c183a101de1c3c3ad883f0ede03c469c80c502d20a3c06f8d2309d20b5c6a48d9b05a2204437585530be103be0c180411ae203c469c81b703a235240778d968307060c0c641a1899212c20c6cd8b018a01046b88d81070e2de20c1c3ab1b3d042631885270a9a07a42c740ef82ee0b442a681e90355031606280f11a7205a46c081091aa608cc6cc8d0d0a3e00c40c1875f1066204c3d281a11b3616640778d9d0da6171c2dc8d97086e367c6c7818d06360cfc0208d71070a0e1c6c58213043a045c169837a843b14ac1da82a28427152432982d50dd21aa434b418d81e234e40848d530466366428f81691b02343401881830ebe20cc0778d9d0f4a0632077c65101e234e40b480411ae236040848d530466366428f8d0d0062060c3b0881d0e8603140948177043a084c1c38d8b065a03ba10ec65101e234e40b481091aa608cc6cc851f1a1a00c40c18761103a1d0c062812902ee0c6c077cd2b078a040c07782ae842704246a980f11a7205a46c082331b32147c68680310b1a060a0d0c1091aa616940208d7101e234e40b48d810466366428f8d0d0062060c3af88330f4a367c31481a11b160e1c1098d9d0da60cfa109cd810212354c1198d991a1a03c469c81690a3e00c40c1875f10661e94109831b0671084e32881091aa605dc83f822e834316940bb832d0dd608bc2f885f50142154422c4109808235c407881091a920684108821304b6366c6cf882f042b168411f42139ae203c469c81b70e1e1d6c41f876f02d219340788d3902d235c40db870f0eb620fc316831b0ece0684277859f0336366c158909b073e0df2084c0411ae203c469c8d8102ee05a410a810903a2365c2a687c10c96348c6c5809d04ba084a084c0c502521c3c3ad875d107e21043b78799021205dc0788d3902d21fac0d5801500b214042a982af1a46366c18d809d0b3e098410e421581e234e46c0816903660a04387875b107e1dbc10a85530f7e366c69182d78b3e098404e8218842b03140948d81036603c469c870f0eba21043cc81090eb620fc39b876f050609fc0bb81690362010c02c8d23013a0b5c6c5821504c2366c333831b0436165c84e4215813a03c469c8169042a086418d85970b3e0dec5cd8d9a85af02741a0825d0ee104260208d7105620b4417c83871b1503160bb87131a92031402c82d70212354c0208d711b021c3c3ae88410f321fac13f828105061efc0d882b105a2362c1c382fb0d321c1c6cf47bf80b21fac16b870f0eb620fc3b78501034a154c6cd859f0f7e362c5ca817701e234e40b482af0636086c04a8b8e8fd70b5c387875b107e1dbc0bb81ad0352154c16887ea8f8315340f490c885af01046b8817701e234e40d981d1217a06b2062c7131a920b5c0848d531a46031412e82611b16366c2a9864b05064272062c1091aa602743898d4905ae05dc0788d3902d236043e0877105a21c3c3ad883f0ede1cdc10c82150b3a167c18d8d991b36187c2a985f30c9606c4221827f008603140a4837a8ee303c469c81690ee11f060208d7101e234e46c087131a9204246a98169036607446cb854d0c961dc66c58213863e08543b7883f04263432389c1091aa601046b880f11a7206dc0d088171a4613a6025825902d21c4c0ce84e909de05f43e087448e2705a43b38769107e21043ad877102fa13ac3a241a181e234e40db81691b160ad46c08713034120be31486eb0be213dc2df823e902f0e7c06f87c382aa059a3d3c81d0f4d1e262a385f085af0b5c6864745813a096410c470984b6150c38447338c520e84148464b82ee0b440d542d78b2e04246a980f11a7205a4018809b0c9636642d08d811b360b5c3ad883f0ede086c10c87bf0636096c6c58d4905a2204216bc0411ae203c469c8169030605ec28c81b71b2e0b5c6a446c782aa0dea325c0f1021216a411f43cf8d160aa6264858b0d8504260bb82331b02366468681091a560f3c1e282a8879f03c469c81690a3e00c40c18761103a20bc0bb84fb0a0e142c3258651045e367400686c6878b05dc83f82b11a1a36040208d7101e234e40b482331b32147c01881830eb620fc3b3875f10661cbc3ae88410f3205dc11785f709f213fc28485971b360f143698d9d1b3e0f3c6c583870e6606cc0e88d970c764282399c0411ae20bec34c8668879f0ac40788d39006201046b8816905a235240db8543033e0f3600280a2878b03c469c81690a3e00c40208d711b02060c3af88330f4a204c19f85b90b8e0e1c21b8d971b16363c16982d50547414c1e3429582ee0b44157904f0a02004c0d8426582d206dc132819a821303c469c81690a3e00c40208d7103061d7c41987a50636))) (q (q (ReplayFast.packedGroup 6 0x1d72251c83b09451fa641d88388e9f211c3a747cf908e1f3a26bc85109ad1e6e428879a8ef321443bc47ad8f5a207a3f3c7ad101d1f163d687c4828f1fb40a3473d8fda1cf2393c7ed0e4d1d0e40e874289eb20fc27a43d9907e0f62111c83f04451f9641f88188e6f20fc39b44f58ffa13d23f1c80309e91f1e3ff84f489af1f9c26b474f8fd2135a251c7e309451c463f284a287b31f1c1ec41478e9e051a004c7110011439e33c904f8da2051482750e58a82067e0b5819e89c3136427050e38226053626f814ca1c31304271c4d909c51b8e26e86e2a07319f481c503789be40da84dc4cd213503ce01b80f2843b05cc10e42d782da0b5a07dc17501f50f3e18383cea19305cc864505982ea41625b9c17716e5437e2a990508bef05d42fb43c7876a0f1a0c7c171031d06be0b981ae836305cc0d841ad82e606b20d5c173035506a60b981a887930ed41e443cb876a0f2a117c175045d08ae0ba822a9a7303c469c42ab82ee0aaa826c3732099437634686548f8305cc3e048cb8462232a86bc3dd096143561dd83f8a1a711cc2d79014a1a30f6c23d841ea18b108c21c50c3821e40ae26084d902662e3c81550c1898240cc38fc71f0ff542fe0738090a17b0f6c25850bb8db61b2438186d70b0a195c36150b78f3a1d4a859c37302460b72858c52d0b2142be0cb8f0289cb136427250a789be04340a6508388d2420a850c2a30729427e3d783928f9320ec3e4509d898a04ca427c85109ba213c36f478b90661e2a821c0c509610d6e36884dd06b61a1436f43c5878a125c24a9042a1371a2c18486c4a13319f4350509186f203ba247c489091d40a626f9028a1070f4c1fe507f87760fda38bc0090fda1c5a326c4df0c9941860ba9060a0db0434098502f89be0d9c81747d190a21f42413c36520d9209641388248f7309c41a983948ef71ee43bd506d832e0b02835c479208d0b6e26f82da855f0d1c0868391055e1652832c5b90f61413e1b0904389ba410a03dc07b0d3d192e26e864aa09b048c0ab4d2b89b21b246955043a0860532822c337072140b61ba80eea053053415783949ebf114c0694d9d85460e4a03dc575106d01ce03d807300450e1e26c84bf070d1e76423879c9ad312241dd848c8f1f21443c747e190a21f8425148138d1a1a442874551869a154440947f78e1e0e523a8c4d50ca115463a883370aa11ede3dc87b68e171fdc19b870a9a93215c3e9c8270fa52e3626f8367171934ae36f86c709c9348e2b286a08ecf13741b4876689c312f423a84e099f315342c84cf78d9219425cdc49f025d2e363648b8d205d1e5e3d787b510a21fe43a887f70f2e0532326c64d021a1fec0a687598f721d623c8c83b0f212e560988b8f8fe61d2e41d874a971b410432842db85b60532385c70b072121163da87f90fee1392316c34f0c5a199a151c2a3109d20b6419882c8e9b13640a284e30fde2144086835d0e991d7e3af87509063114c2f947578eae1c2c1c9482f84c23d7a40bc3770ded204e08985948fd713643d787ef10860e4c273860d0db11f763fc87f68fab41140984093821a1652048c0910016024a3dfc2e907291e5e24b84e48f2b09d41ca47718d9e0cdc36b476f8bc6179c28747678ba61b821e2c4dd07891d7e42887ee8e9b1d440a643c589ca1fbc4288751109e0f12132c4dd04c91d263dc87948e2740cc1c8870f8fee1c2e3fc87b48e1313242c286c48d8f1fbc354c851109d199e26e8685069e1b7a329c7ef2065194626e868506ce1b7a326c4c109c9192e36f862d909e154642887af072109961328551108a125442387f109c9171e1ed841e8b830df436b45b9908e21122cac4df068e05140a6458d891212d42488555a09240ca2a8c4dd0d92099436f8845108e214a2a4c7dd108e1d221e2c14d09421b7a1d0c6890df60e761b786f0870f1b5c272837d8faa211219fc7f90ead0be63fb87f910790b6e1c882af8ea20a8e42887ae852b046c34982dc84cb1b2436b417f807205fa114c2f5098e04ca109c06d031b1d9c41f87208317155c2aa84b0830716942f840ef8d261bc2062c1730aae062a020c0411ae203c469c80c51abe0724109820501de165459740ef8452348c1098d4901de060c3ad883f10321d9c0208d7101e234e40628d5f039205dc0b4818d014241646c5822f0bee40b42cb8d9b049e150c132819b0bbe0e1415888308453084c6a481830eb620fc3b380411ae203c469c80c51abe07240b4824d09d2012c6a9819d031a150c2a08d8b1b36365c2d2874c842703bc0c1875b107e1dbc062804102ee03c469c81690426362c16888110f0e08a41178d231aa60b5c6cd855303561d34107422980b2087410781a8842701046b880c51abe0e2c0788d39039206341098d52831b01046b880c51abe0e2c0788d39039208a40c6426581de01046b880f11a7203146af81c902ee028482c85f7205a1e5c0c14245a18a1d72114c0ef018a357c0bb825304a2430a077c0411ae203146af831b01de362c1c58d810b1a060a113c2b50a86099210ec54d05b5084e122818d83061d74420877f04f1060e0208d7101e234e40628d5f03921c3a077c31b008235c40788d39018a357c0e48169065a354c387875b107e1dbc0778d9b0492167c10b40ef808235c40788d39018a357c6a981c90e1e1d7442088090eb6) (ReplayFast.packedGroup 6 0x46ae2d18533046a170a7fcc2351ff146a641287f4a16b42d40e681c103b234b285ad0b503a606ec6a150b5a16a34ba8d2c5eb0906192200bc0170032204a8c2d071073145f61908f34a2db058489ac049062d42d60e38e8e9ff314cc85a4d238aa644d24cac99908e62652635c58922f924be23984e29257058c4d248fb8c92114c32148f78a0614242f9480789f217ca3a8c1b10d22154c37b474382c627fa39fc16314010ece8b684e4820f00a48538151099e050c0a080450946041c1d9873e857f05ac0b782be8daf46143f846a38e86041a330c4c70261172e23f8589083d12460b189f88853062c0d843e9849a0b0217fc07d00ea008a024c04918ae0bfc5ff830d18c631940ae866d07360ea4578865f1ff20d8c5d643d98d9e1b5a024c30d00920c2e0b189fc80931a8c172830b09220bfc602810f0cfa24ac497848907d2130426c81b3234a40cc860865b0cc21fbc3f887f30fa21f843e787e90e96012484c8d2302621574080848b00da203c39084f507b210a42e5846d0896025c21d8c468d47124418582ff0cbe469433dc16313d519de26084e487d30fa4248c16313ed0fa618584c105fe0b940d990330fe21fcc2ba85b90fd20fa432f88450d3e123424886a311ee23ec25086770cf604043a883ef07e640aa3a8c5170ade201c40484f50f7a1b341e085ab0da90fa681987f30fd21fbc35480d509120c2c26084d905fe0b946028c6b0cfa043c84c87e1235a0fa4253815d15ee44843a88c1918e60dbc37e86f087d30f442ad91a918720fa48d551ad98d646b461c847f13fd46b623091ab87da40aa8d4c41f00c243028c3c56f22d31f9c3b2430b861a0c2c17f82e5151a2a245438a7b151e461c33e865f22d21a7a8d3c4a9095a10728b1d16321c546968b49038a3472bac2328aeca3431464813842103394636043918ca33f1d7c870519d8d0a34aa8a9d1530781466e393880ca333114c242519788ca4656211844a823b048408e407b8cbe01ea8c9c5af0d9e1b6203dc07b0919464605c8bb08fab044c3ea90e2a31f41c4397505984724164120518d8b1211fc20d518b8cbe315a8c3c4bf230d462637186c709c5461e25c84c71569100e2088403096146163e7843c909f213c2715183821e04c2247c3bb091d0be634f82f909c54606006822aa2ff088428747498e92216a112c2250efd45f61ed8479083d45ee1a687fd072145e68428218a2ef0c0c3459166909f213c3f751758cbe1a7a8b9c4c90b0a105a8b8c5b90ea545be0508022832b0654106516da05e1fba8b5c84522d30be481951678dfe1c228b2c5eb08ad458e3af9032a2c31e4c3c8833f10aa1d428afc14506c2457636883c4934326845bc515b8fc6102c1e05159a0d20f0217bc2f70ace1a8a8abc58b0d8944760a2911c9343058c0ae89a0a2ab072c7a951538f8a1d928a8c16313a5453e2c386bea29b17bc2f6850ea29714c41e551498baa184a8a3c6cf09ad45160898cf70d0a128c42a510da21a1d4a81ec529207a140433551438a6a0f1a8a0c7dd09c944fe1ed8456a27b212c08cc7dd09cd01e603c8119224d44ee1e98838a27313342c383110d8944de25a846f077643b289ac059036144ce1ba86f6a2631a24377512f85421952896c4a5095a04fa895c68521d144a62c0850ea24f1334188813ea24b1f4c3fa512388ca20e2890c359028a438a88fc5470be544761b090a6a23711e488345498a9212425cdc7c907f10ff61ff83fd09162e6a2acc1a50d2a156288cc69306f21bda88bc3770de1445642a810f0945444e3e98754a223174c370510f89aa1b7a817c0d50d521d463a8902ea21b15d4246506181424182885c36721f61942884c6790dbd42661779098a20f0f6c22c5105877643ca881c10f05de04ca880c6791a5543fe1e98448a1fb15b43e38808824b00f41e4411f824a047a87dc85921f30cfc0a850f781aa43d63f784e4a1e7197c8199049a0921232878c6c709c921064208278a1df11346a486e0a1db123c2ba87f109c51c7638e8828823b047401150eb8cf243a636486dea187156c36146738baa1132336c67309f619b21f3c67d0976122432f9039106a20dc3f0857507ce123284ac4230891417e28c9026a0b7154c0d84325864a135a428c7170fc520fe29583ca8a93152409741a38346425234ec83f0d39211e2d786108e7f088c39f48458cbe40e2420c8050f0920fe24e83f6907703543f784e29073108c22348338282429a413c0090e5d207e83a80ac903b1be438448198d161b0a407c02901fe01b4116872290070bb4861411f823e008a3ffd05b0b251ff626c88448f2f13643cb47f98d0a209a3a6c4c10e9905fe292817e8e8b05ac3a242ad8a3a0ab23f6c1c720bd053e26f814e833305ac0cc429d82de0a7214cc16f05310a5e0b78296853705bc14d419d82d606720cdc16b033508660b68218843705b410d421782da085a1e0c3b107810f0e1d883c2877f0ec41df417d82d205f2224c4db089112462448490891b122424644e789b2139a36fc4dd0dbd054e26f81528297137c0a5415189be0542370c4dd0dc11b7626e86dc8dcb1374372444f89b6113a226c4db0899111e26d84468897136c225417b82d205ea388c7f90e21002641980088e4b20cc39247c790821f1a116c84104591ef642087bc8f4721043d1475d9082)) (q (ReplayFast.packedGroup 6 0x319434c861b0c4e17ac62680b902a21d4c3368c57231615d47fa8ff108621232083c2f5021a131c26f867906aa1b2436f8f8910aa216441a8747067e1a7c11481310cbe041a966c35117e13e2606a86a91f114b2e6618369179d4b2623d9046a58f318413a8baca4df119c05c926ea58b0a0411c52c189224b02961c351068e2f12960cc2518ca2a2460992bf85ea49ca95ec1b107c2154c22f44ff89ee13fa34bc5030a161a5c936421d840a087410752578a060edc2849256a577315c1dd8c32a5730eec64a52b78466171295ac04f019d4ace35486e2a0fb00fc83e52b187920f1c844803d0a56083a957c1a9035601740c5526386d20d9c5de41a782ee0a7c0d34849a4c6212241fc407107d4ab62d185be89ff13fc2df52ab8da6406a7dac04f01153ade7da8eb703a635d238ac71506714aa611b85c4a54b4a945444fbd840e4a0410742d385aa0b4c2584fb99ea63ef43028fb8a54f13ec28385bea54b0bbc5ff514789be451a667c4b90986333a951c42308ca176c42b86e2a543119427150938a66424a328c3670ca14a7e10f8332a52f14dc86c4ca5994a0d841b48bc4994b4a5c652529d88fa116a33dc67b09214a6e33c904ea52f0d745f8467b8cf6439c0b186770fe627fc3f4884513ed49d61b786f28cf724ac33d90e782c6263a33dc1630cf51bf61ae922e8cf749d433d86fd13fe043494b89ed21ce280294cc46f13e14a5e94984bf140219e4695836913b11bf61b886fd01dd4a5632f89f6a5271bf481652918cbe2ff28d2c35f109d285e2dd850e8c87469432149e9942e48bc1ae89e8a51f1b24427527d88de49f293ad275184d4a361ed80c6a517079c944c0530119412623783bb2092138a335c5370cd54a1e8e086f6a50b0ea48165283890e115a940c053036149fe2378a28a4fb0fcc220527ba4761b7a93cd06d24ef2e3c33b527582c627ea827c10d209d49ce19b82aea4e31754937871d0c2549be2ea9194a21341941c9481b8016003406747c78f8e206a7c6d11308911f5606a86a91f190b6e1aa82db09aa192a328c10f02621f543a384d50d5219427c6c3551f13442426a90a69e6710dc7b44f279856197c61143219e4e3ccc7c683211f8d3c9e7c48f2d063a3c9a7c4c327063e3e22936c3b709613eb67d68fbb086e37c2935c17702e60b7a934c35506922b9251dc41f083214ac837407188e6119c51d406f80de00040385147828a451a44cc8991136008a456c8ad115e008a883c47b220d4906349868d055547360e091cca20b12f488242f7898e0bda885c113221548462d19240a1470da490845298a52428a8efc1d123bd43ce25a90f2a133131c84c5103898e440a0bfc6c90ccd05a60b4817e855b00cc15650ed896a43b2933c6d106924422928c6c906aa0f123cfc3290f3e1e7419f885324a1499627084750fea498e4128616888f11a41e984468933035426f86cf0b2a051424c84d6a387108c8e15261876e133434484b0a4bf0cdc8c9525d898212ec4bc525b894e0b7a92cc5b90da940ee27e850b0a12140c81d52578be2117a92ac1f3031d494e23f9248a4a30514927c3610dbe4936250814ca48b0edc4b6c6932489258e4b6846508de258a4b6c96d08d22582925c46508461b5c8f35249876a0edc04284cb0831459623e83b722c945ce1da83b722e5491e26683b70d16491608d84b0a487048c17052418466170a4a8c94f0776254291fc97712d60eec4bf466185ea1982063c0c708b148f637c9130a2534704377457b8af644a291dc4d50c9923c647888f30a1d48e60bb817506691fb60b587eca46f014c04552358ffa0e52919c0df01a548c62a681aa917f00c491048bb8a9a0b240d54073917e22ec039522f828a429a90dc52d243548b691591e0a43707ec01d818e83df07bc90d522b8ec641d41b5522980da489e3938762a363108c36491b0a44b105404652238062025c910d2010731487e019836aa43b26e41a38a16a437153402981aea433167410c52178aa606aa3d4d0750f5145e62cf825b22f1485602c81a8a42716642db521186aa0d9c5db520f80a606b2906c0530351482e02992098a9a06b25abc04500d92b360228068958b2b14566836316ad2b161b483651589481e83891e0a40b0f942404325884247c2191c3230649480e3d38338a40307943b151ff808e47b28fec1e723f7014c8fcc553035947de327829683370ad40cd419f808e067a8fac59f043147ce302853f0add47c6025826723d9472e00291caa3df1dac0ce51ed8a8606728f5c5fb238147a605085f6a3cf12d427151e5938e11944e251e38aa643228f0c03102f50aee26686c485730aec25082b8a3bf07340e98d56a3bb00cc1e090690149476e0159026a3b3168c11980faa3af147c8e890730b6d474e29f91d2a3ab026c11251d38a32461c8e848318b42154c30e8830a3a300c481351cf88124222112c59f049209f41128218a39b012c2a0824d04fa472e84b819ca3931f1439451c78136090c10c51c58bb61b828e1c3d308d211228e0c5a10b7d46fe06e8486a37b17a41f08456a377149c29786bca37312f423484e2a36f12f427147ab8a261eaa8dac0590ea146ce249849f09c61d7c0a651b188da174442b86dd092a12742719125088d215e42b88590fa61f74223849309c546be2c086c2a35b00f4295840f0795) (ReplayFast.packedGroup 6 0x1c1c2e485eb232a2a1234fc14b05e6057c5538bb9152612fc27287fb0f6e1fcc3a587ef01aa420434c810d05ea08a4030869f06a24c2c0a88395015e02e41378c6d25c603b2636cc0118ea2fea34fc699173e40b489987070b9217ac96982f5097e13943f987e90fde1f4434f849d22462ea2549c4bf09ca1fec3db87f30e961fbc06a90810d322a4c81691330e0e17ac54184bf09ca1fbc06a810d174e0d449818150977312fc27287ef0d524b6454884bf09ca1fbc35492d90ff61edc3f9874b01aa043417a822900c22ed41a8930b02a20e5463680af017209bc076847d18a92a4e5498bb9021a0bd41a8822902a24c2c1ca8061015e02e4644826f190a31d623e80ec954f052c61584bf029613943f780d505e6057c5538fbf14fe48bc6044aa7954e12fc0a584e50fde1f443f982f302be1a6460f8c750fd229fc793903917e931d681691330e0e17242f58ba3232a3082553c4bf029613943f786a905e6057c7c48aa68e7f0d7463a42f3829605240b389ff13de12fc27287fb0f6e27641a8873f05e627cc4de92db13e244144fb42f385e64c4a959c36921d54a4618d91ef8fde03549774a09956602e453c49dfa2be27b24c9d03313ed1e9695987ee8d43264c17584bf069a1ff41ca92eb21024c2c13b84e50cfa044c3f787f301aa1e3c3f4912102a20b04350833d009615048f787a4932712fc3fe84e50fde1fcc06a878f0fd24bd2420c6cf09ca0df436c4743a522301239fd08113d51b360b0898e8297052c0b090e68297052c0b1873f13b219ee25f90f125f915867ec86d3202915764ce915f13250dbe3de88088297058c0b0898f02c6052c25f84e50fe61fa433d81630aba1d0c0a584bf09ca1fbc3c7836f06620a4c32f85608cf740e44f54561821a282433e82ef057a0d8c4ef414b8e8605840b18385029219ec94a886710c6052c4f9455d82c2058c996898e85ef1b542d789f282970dc434985af08e612fc27287f5104a1fcc3f487f10b721fbc06a810d070a0bdc36a84d50d9a48ec365814b0dee172430886130aba15841288840a65b4cb425f84e50fde0354917835d265f058c4ec532d82c627b20cac55b0329112e37786f10b920d0441d814f09a6138c892844a9e1f1fbc87040fd853e03f25cdc469173646e276acd971daa06e478750dd8aca49925e8c5db17a11dbe86e876ea65714c4837532980564c9e28f9026a64b0eec55a53238cee01ea990c7b50fba46da84bc475212d4c7e3cb8392a12f1fbc8db419984fa425c0cc531d87a646dc3f787d122452f1e1a38bc6a63709c453b5319815e4b2298bc113069a054298ac07b18810ef61de8850a62709c41ca5311a3521852987c1bf23fd4c360bb8175065d4c2e1a88794a5af0f4c23183f8954f4b5c55340c788fa031a38ec46b07a602e42ea871ca5fb19e41b4927aa32b119405c9194a2eb1a4c1ba876f0ded42de1ac864c8ce70f4c3394a418c761c1a516d0b7065512e625c91748987197c261482b948228b41dd8a3889eb13d441552f78cbe1dc2840c551097e13943fd87b70fe61fa43f7878f01aa19f4175834d02264bf441e903705821a841ca81510cb2050402585410382093414d9081033915462a892f6a5f313f401152f7897e13943fd87b70fe216e43f7879b01aa05141a3833725f11d3e97b874ea5f31b3c3b884990b2a0cac0a7839306521b6432c859b0222027412392f905314c262928398a277016406747578eae053287ac46322751f5625f87d521e94c1e25f84e4a60b0bd4157455185d61542981c0b918794c0613a9234a5ff09d44fd4b9b97361fca97ec67d02260af48a08792907b1a448a0883c85f312fc17c52e3a05a4b8c383471d8c2a1c7422652fb83fe164a814c35104ea40a297ccb4b04314bde21786d8a5eb19f4175834d02260b043508395239a0542979c10d02954bc636c84d108710e5e13b8396898711c426152cf86aa4b3a977ca8f01263062976c2eb05ea29ea84ac46521294bae25f82eb22f54ba62f59132a5cf0d1c1a68bf2a5cb0eec60e50d7866e27b2261c3bb0aca130a646c3bb191931ae0448c6a8d2b1a5486b52e38e02189c899c69322651a7629883c68987130c34e52e182360c1409f52df989a02e45d6506598ae197c632438fa0ca0e3a96ec3db08f628ea96dc11b01120c14825407b80f6057c4fc48378ed61cba34ec48d0fbe15d43e588370d39415e82b869ea5b30d5487552d7a1d60da453952d5a52a27fa969c65f17554b4624e8838a59f0d445da52cd85de2fd27c4cc2d1f120da45d142db8cf20b6a960c72d0e4549661a88275072a40a43d884d524b14a962d58850978f0d541a88bc6a3171a4c3774ff58e9e1d4a7dfcc0906ba2e8a348c67d05d61a7a330c2f50fd21d2c3c890992072198411482bd0582193c07a86909bdf1fb4023821296db2db45f5827716752db6138827516d91a4614d90810fd9131e030847f01d90f9e1aa92cc820f1a4437b407b9512041c952869909220c545ff8bad18ca19f42488c25021a131c26f869913f23fd4114866d18ae462c7df83e700f637bc61984331f6211fc3834ff5869a1d1c3a580d50f1e1ecc0a882c1049a0e527f8c351069a2ef241ac7170ed9041e0838a888263021c0764107a58212446128919021a131c34c8c65020e319c1ba8693205a1bdc5d683510e0e)))) (q (q (q (ReplayFast.packedGroup 6 0x4f060f48cf8a4ab00ec92a514b807a452a9dfc4ab0d794ef6013843320b943be2198a2286df0dbc2b94d9b86aa4932429cd9b07e63ffa24dc8530ea61b4424d8594a13f1324345830722ad1f5e1aa924f066e427a268c5db21dd113e268844e8ef71dec3eb53bb84e22eb2990d32107294ee619b9382a08b0bac82253b78d160b7a9dac6890de14ece1a08392a5470d4c95153b1892e13929d7c1450c994e1627b85470ce21af29b1c46527094c4e264841ea0bb145c9894ed586ee0cca3a2c5430b3e096c9b144efa152421482e84ef0e8905e60bc8e97038e3b520bcc17903a63b52736ce6d1cba0fcc69353ad9b5640741f9900c9aa73cdc1f98d529a1700b468541078356485c08353ab829601ea9bdc33726f54ea61a28b70a74f2bdc19b8ae48157167404d80ab211a08629d2c4390bfa0fda3a1c74318054b9e9ce8af695f74b9c9d28afb068a2b5a9d2c34306962b629d1c3f323b94e8621b91dca443147c91052d5a5aa27f29cfc52323b54e7632f8aee97832f0456d8359176d06862c8858f0d1606827eecfdd206a3f4c2fe8fd49fbb3f5c7ee86091fc14e6e7cf8ec3036e3c0a9ccc62524794aae955901e9d27073c0e18e92a10f07d48435397a53e008a919c4cd0622455a847c15524650bf617e908f05314e561b78570a72704f409a84b0833f00ac0cf93918842409a9c7c51f23a14e363e886a91072127436e538b898234aa9c4c47309cd45068a0884aa70f0df4271479f8da205141b0879ea2231b2488853858bb6108c42b91c4a20312fc88053838ffa0e4a9c0c495228113d627a8664889f1274227537f85e20aba9bec05f03594d8626087fd26c14dee13a834507254de689086cf066e03543f55377897e43c4933510f8f5e1ff43cb86a9092a443a316c2e90c594dd633c82f50c954dce1aa924d213d2e6e25e83d317354dc629386bea2b70ec48ad46f58d121bd29b7c6eb0be94db62a690c8a6d710c41f883c0a6d3101c1e350cb89160adc8658664818b12a416680c48d2b046c2658694835f026c2ce821a818b03140d7805d09610c961929026801b004c006808ca43708d490d53678026003404546a38bfe484a2c9c5210732122c351876088231aec20885928533193c14c5227805a489c0365365813a0b5c05f873d0ee94d8e0ce800504314d861749044a3070ba48c1535f817246ce0898150902717ac40986ee9f1b02e41a8814f23663e329aecd8707e63f429adc4c9090d4d6600a801b01a14d5e302860b20414d5621b91d6a44f489c0b446d7884611942d786d709cd47268e483c09e0f065c78352f982e24be486c5353a6a63dfc3018f78a6a7181c3029012a6a34a644f9534f808a4d36013806c8ea304e404541218ea246d40908156833706f40cd534ba6921b1c9335349897e138a9a3c3550d921b8482090a6a68b3de47d981c91db52a4e35487d10bb62a4c36e53438b460cca9a0c45708b60f8c06746c1899a1b020c8c03b0321207e2db881f10294cfe01780a2a67b07348e8533b812e029a99cc04b049a0672047c05303c2023a99bce9f1d6a07047485335891630fa976c38525da40c2999c6850581046608c8828a6630d2c3ca5135a26a0c52996c6930ded19863f786a924ce1fec3db878f0fe60bd433c810f069e0b043718395049e19826a4c151029e127c25084d309aa113c6a486e4a6070b249815323804e144c21b931387e60f02849c23521254c0e0ef81a8a08b0d0c82251398d121be489c530180a6079c0d652fd828a0d1c0a7528d86aa4a3297ac11b0d160c24935528d8d52035494652ef82a2125c271483b8eaa20ec3e9849308994bae41d922ea25f12d42464ccf8d1e44ba408c4bf199d123e25b848e8a531884294478785a20cb43c38811045d0ff626283fc80e7020c039514589ba45122a4c4bb0a91493e0a286a901aa1b4492752d98aa6060a969c0a122754b461e8844ea34f40bc8d352cd83d20a42637c14b18dd4a468d6803d079614d4361528d829e054426a849a977f0d341a88bbe889702e42254b95972a138a926c0d50d521b8437184d5249949e629b8670a3df15a493250db847a436c11c51a78fde139a8c8c57b041d069e15081a6a2f71b2436c508186d24202882c2e7072943e68c88c50a1771be481647d581721f52840c6c9238a3efc42c849722813efe7df91c4a0731304174917a9f7f216405c90f89f131b243704449a24a1122793c2ed0ff1322659980b916b932161b485d324761b8442c8c758fba19da639c4c1076531b638484c9217530162c2841a825f130493c406580ca040409747e38cba198c3f14bb986d24712553c019003e0edc0678458953704340a848518cba198c4284a9388ca4b42350c351260108a604482288d3f4b3453f455189163da2179c47b251908a626591a7027d052e25f82f302be2a9c114814b0aa22a6c94884e48aa3311c8f79322829708a455382f302be052c54786990aa21a7c81691330e0e17ac2a8869f2266172462393230fde1f4435047d586a20542350cbb3232a314a34fc6a1180915463ea8c7284532a9c179815f097e13942a887ef0fe61fec06a874b0f6e1a7c53e810d05ea08a40308ba106a24c2c0a88395182a02bc05c826f01da11f4607469f897e13943f787d1154e4204179815f02961a645dc8a930d3e29ec538902d2266) (ReplayFast.packedGroup 6 0x1f4493788f48897142c27e85090a06245c23291b10f7d109e082891711462274454844b0042004400c801f0c5a226445488a3122e109c45887130baa223a213c465084d1c4e3168917114622a4344871308ca0ed41db931d0232228430884c90ab6049c042841c8c5b142428188a9122e228c082889d0c5a227c2f98465226622c42e888a523ce1fbc3e89123093a4a8c447462d9152245c082889d08970e8445891b1115d0f5e4348929122e217c4b1862d08960f5c91e879511610f5e48b892910d2217c4b1862d07ad1e960eb81d11a5d0f5e91e885f0f4a25dc4b591b70fde1f441eb91c28f4b11a446b444b90c221ac25e931d0f4a112a435c85f247a25ac23488e490c3217c430462d90be258c48b85c90c5a2186451931d114118b642f862d12c212f44b189170a12140c22586db0bf1112e4bb868911ce1be42254857a36e366c3f7462d90be258c48b85fb10ae1f443f792a123ce12f431648578b92217c87a919511c9134625e90f50fa213423dfc46911e11e9623488e68f2b176c44746dd8846215c9c686dd0fde12542714713914616bc457467d8992107226dc34b0f7d11a605c85db06d220ec6a444278d0a227c45488a5069e17443d291e6857b1a2437c9116820b0af408243878cf20e1a1ebc0b911e90e1e25f86d123490c8e1da888110fe222444184630cbe0eec80042bd923e052c15e42bf92fe197c4c442bd912e057415e8105057e229c0ad886a857f01ec4b842bd870e041425f890d10de11a448b814b0f2a0af49a492a108da25ca15ec3e510c21fc42dc83af25ee22244a282f509121fec3db87f30e961fa43f7878f097e136c33e83432132043c88191830fc21c4c1ca82bf057a07641eb8323084e203a430c94111064d844be479582b2225a1c3c86f020a11a44868917070e132c922815f0f2a4d2c4384387911a218408284bf121a245c437879509c61fbc06a934b05ea024c1c3479588da21b21c3c38710de261408284bf121a245c23684e30ff61edc3ca888f121a041425f891708da138c3fd87b70f2a4f8447a488d870e041425f890d10de052c44482f502b622a4451892f0ff61edc4478795868a1e521c3c105121a052c19b86cf070e197c452815b13ed21be48b890d08d2041448f888d10de1b3c19b9295070d22361da9253231a056c0a58873114612fc95093e70ff61edc3f780d505ea024c1ca888d04e2223a443c34327c90416082903a90f311b48f387f30f921fc43e784bd07a6108c1dd93a5263911a6487891f1222245c2118469121a04144348879110e056c4554887828a3e34477487982b612f495087ef0d52499c3e890f50b921fec3db93ab116222bc82288fd2232225a43ac4c9061a455a402ca9311c5193e25a90488c5b25ec42f8964820b041443444d18fde4a82082c10502c62432085c1d503863bca082c91f100a225c48b880509a204148af893924c2042c2ca80d50fde18b2082c6cf020a225c1a38145078a24e2082d26102161a6444b83370d9e0d1c0a285950ea603543ce85b90fde1fac194832b0db21dc481984e70c9e167428d84650cca04142db44d1900a134448b887310ea46e444384e690eb05141a387ef01aa053c05c8874900b1344475880510f1221e43f846108da45cc44348eb89a2245c47586cf02b2222c1a4888126c621d2475c4d113122224923894506b621643ee862d922e46e44b484e708c211b431692491499201608b92608c5b245c234846122e625a2268d3df122e4fac268893906921b3c316810d028a3efc32688ea8c5b1b3c1a488a709824fbc27244d1a7be4fac19b891709a2260c4bf897726c2251c65b84c927da25ac91f8713226e04ac5cd44d1922e4f7c9f583370d9e20144bc89710c5a250c65b84c912ce0f4c1dd846311d60d24367831b122e0ed4284801f0a06176c26885f9045e36741238f3a90bf11fc8b948058692497419b86cf075e13949b08d2b04ca1fbc3f887fb09421a0c33f86a90b721edc37091c527d21b641c883930bae146c1788bd710be20143c2827c97af1fec3db83910fe61d2c3e48699075e32dc264885d11ca239c5eb812b226e23a29f5c91727d61b441a4898112ea4d8c47953ef8fde1aa48e2888e97af0f4c2348bd702660fe428b82f121f94fb61a288f4a7d74f7c49c53e98da2174437053dfa7be0d1c0a2864d123d4f7e9ef8896a7cf0d1444753e5828a458a9f1c6f9229d4f7e9ef88fd27c30de400f8019024649b29efd3df12610e5e1788396a7bf4d8448f53dd85ea19e425c53db87761b4c21c526d82b603440ab5083869e46720c8c1fb032141ce1b2919c996f1a2c091926c97af12f484145b58b32147c2da907323b5285e65b85d517ad16f62de8a16a7b31a2c3498704a7af14541f98136a0f714dc83d52b582aa4ad29eac1f7252d4f4e272849521d14f4678192171fcd4f3e0e48ef2a79b0ba499853cb8ba24e329e4c28d0b0e1922999c1b71e9d194e6cd8652a2c3044c8b09332904f209c0514d9d8d920cdc1a48d9ca0bb09d45b84d9d9b3a1b824eac9d708de2752793c10f1e4d3be6016905c824f0064010812724d93bae77c81cd1dd5351e7498d46a78f0d8c9af509d80ce42729e2c2c9242d4f0e23c913e971f2e3c8c140bb81761cf43b645c38b42187c2e142b78c7e1c1a09bc037056d014602881370115)) (q (ReplayFast.packedGroup 6 0x35a22bec155073e037c0b3857d02aa0e7c1c0800d2136055457a457d82aa0e7c1c0800d01be02bc0b3909b143e27dc5228a512066130e94687ee84174eac655401d803a423c2be801d0dde0074006839f211e037c0aa85eb0dda0a440b3845504160c4415d4455899602242e3420b803a130c1ba8d23073e037c84785eb02aa059c14886ed08aa0034259881b07924e4c33688e7041607cc3ff866d11ba4b5440983ef203d239e8ec92a711cb0aac19a420b873e037c148828f001a08fc441820a8fff1ffc80144c382aa0e7c06f816710360f2400e908f08aa0dec2f58291060a239400684c3200619b43ff44c391ba239c70e896d0276130a473c3f507de3654472c13b12d9237642e8cd119ae052c58c485d944611cc513457d89561bb422b401d81be05541cf801d02cd10c62188e0f200610d480544c39b4a401c80982d587e243ba00ec155073e0e0408d857d211e003484d88dd05aa007406f881b2096217200ec0df103604ec33690bd0792239c00e84c325324064801848b1d0923760aa839f06fe0e042be858290bb19b41e488130fff1ffc47348138cda4b5480747ff8772106c40984331f66367c80c87ff2025204e6f88e1d1c4a34543ffc3f30d3630da218c431202a10cc7104431886210dc70c45838236037c0aa83350142220c89d925b027d15f60aa839f07020dfc06f82c30596059c9c9833500b6028406742a3872a0a8c37044c395e24eac63140799bd6130c6f6400d81be05541cf800d02cd007662b8c5b02962bba006d08f02aa01e4312863d01be4d04050845709560e7c318863b27861bbc1bf8381066a0074161800d225900762c385770afa19b400e858186f6462c1bf401d90ba4d0400e80a10b4e204c2878ccf0701130e2188de88967005400d80ce842b17c40c1821480f30e7c06f829102aa059c03c84b307021c1496d8487207a239c472929925aa406203cc39f01be0a440ff820102aa059c89681f5051e423c2c0858b00f2033c0508487047e470422b44b382aa0e7c06f8167052207d40ff8201051e12cc2c1904b095e015c06780a1047e290489444b3873e037c14881ff040205540b3912d211e09bc1a080af0ffe121c46e8335042202840678057027e115c25985c90986239e5758c4102963112261c8e52532138c3f7877904da2ecc5d28bb1175e130c5d548e598c230cc62b8c630986319246ec7ff073e037c147832d11ba037c1cf848702aa059c14881ff040244b422b908e8fff0e7c06f829103fe08040aa8167225a423c3ff928291c726bc0a58a368fff0e7c06f828f0a8e47a43ff48dd8a8e1ffa45dc59f04b622ea46cc68b0d120e02466c59f04b6026c45dd1ff119a0862457c9e104ea290a455c3f31b3122a61f983c2914b18ac8cc489d86aa443a062c4af018922661309364911f2bec5e04593806a164a446c03124411efe01c87be9113009c566488381424ad243fc51d26d521ee0308d0a826f148409b408f8076023a0f6c1ed117521c692b80b290df00ec9ea486da2ca02ca435d16718d92186233927080cb12ec032485d954e02ca422c4c120d9172e04385ca9073051419b931e900b461c0bd47bf8a4a454c0b44795899a1c1a389c247013a4862380c701231e4e3a380c031086a029a371c52121951b5e37186d7266e06f40e28ea88dc71b8c77581c903a23bba371ce911d1e075c74c46d7836a06ec99946979af606e475d469188ca28f2334c6691e2e095471e4669849e093473846619b9637941338db28cbf3bc47c082671c9518b65908b270cbe2c92285cb13161a197c588446986a64442213c59f0dc10c8e05c8351029d0afe1b48fbe820b404c80a85fd202d02ce48f8105029602ca082c105123d045e81284272019041644b815d112e04144828323057e02cc48b867908d2045c4ad92a311e5045e48b80b3097e11a495087ef0d52045c254801f003243ac1a0926c88d3142c059869909fa19a4191870112ea25bc32f88e7122e142428185db0bf24092225c5db06a61b8a08bc323022e0afe4ae8977122e02cc25f92a10fe61fa400f8019057e1a442258946822f0c8c05984bf122e045c4a7895b25421b2440287ee822f02cc33c891708d202cc00f8019022e112e225904c822f1a6434b8117097e13943f987e90c5a25149ee887a8c5b1fbc354817f0cc22222234c96f254623a2213c48b1d150c8e28580b30d3213f433484bf09ca4f843f987e9122e0ed41db8159084e119423484a9095e445c40b87070b92189c310931d082e0c8c4b2893d108a25a2234c377003e0064936444b82b60342213c975127e22048b5896e816702cc48f43d789824f34387892e816721a40ad80b2875f119424a849d09c6449441c40b390d224a41eb84270166239c48b897308da04144a485d508d223dc4bb80b90d1244cc37b893f06820eba059c92910d20f5c2138105122e119431680b309ce1fbc3e8926f11b902ce494886907ae18b4225842707421a2448b846511ee44cc37b8341016623cc4a280b90baa0ebe41d935e816716bc2328423075e139c36b87ef0fe203543e887cf24de10e4471885d11b200cc98b9037016e02cc0a088268c5b112c48b8465084e04144a583a112aa139c3f780d511ee23b489980b9262e3002225c91708ca109c225898708d223b2225c91708ca109c22584e70fde) (ReplayFast.packedGroup 6 0x329625e84e496ab32949464b0186a62b52231c46321fd2b86580834f06962b82173cb5505cd335e2c28cd69c7b0d1c3ab827517dd199e1a786669bdf4d6481f4ded8bd648f26f5c465232e44942734de9837e3c0a6e5cbe1190e065c5b34d9d88da30f26c8c45901652d5617482f116a92c0e2d78b029ad30eec7e84d0b865609243704c6b899631aa66bc08508fe4c4a668c46f20fd0b8662d82e0996f0d4c1aa8ade95af0d4c56b4b3f967e2ffa2b9c573233601ba3dcc2f10f71113e183914e88970d4c2ed844b089e4712652c2551b352b5e1c2834f21462b5a16fcc5b05bd31b63d893b298b712c40c5937c97b7430c30b420582e605c41024bd784ea4e0a580cb0106a62b5a5e0c42308ca3e325cdc5eb20d519ce1a58271220911ae235867296df1a4c1ba86f096571a4c1bc9242905f390c4178f1e952b28b459545cba5a2172a173c2e7152917062e084e485cf0b9c5324b258a022c9259fc2e716992cc62c58bda964b141c2f94b1984ea11cc30a4b0388e6184a36cc2750b5e1b6257dc84322f517e61ee85f8959b1a248dd9128958b06940c14aa784a209a430946d78dae3d841cf8fc88daf0e8c36b426586920cdc1324a9386121a2c36046d787563d52363c6c709cd07be0f786d68ce702e43394a4188be02ca51ec6890ded146e1b485d3249913d67b883f31acd09963649375098209942728d2b0fde1fc433f86830d5216e4370917b0a36166427a46678cce0ba485048c782ea08e44634a3788de46da516cd871d86074c7ef4a1f85ce0bc453d4a0b886a01e2502cf2f04aa39020f7ca0b140a07bc50f8f53036a3bf250fc1b7279d282e75d8ead03aa06f46a081ef1d3928165028d7b0392359a502c1cf22a926d639e878293130edc22b80b2930f12949df4985a302063a4bac3b712fa02ca1afc975194a2b7c1af8b2892ff072c7bf497d88fa11624bacca5160d110623883bb08811e262d086190f1125be0a28a2d224125b6296858e92c71c9c444495b8316483a4aacb3b15960da45b7494b939611cc4e2494987420c5a41bcac5106e2cc24a3c947039e075475449479e9e072c75a4945a4be11cc89e484788e6211a447c6a90fba4f4a39fcf9b1e9e0e247d1435795f6223c39f835706c62c0a39fc73f15f91e5e0a283470f2e0e424a0c377066124fe2fe9212927b147401983c09273028406846f18dee18a4378418d80d206348ff49178e5a0292487c51903a6409a482c047037201b247ec59f04b6086247bce211c32182470e48f5804e37ba193cfc91f160c9c79848f388e64e1c8c948f18b5e32f2477c145216d0df61be86d491db003c04646d9a2121b62475c34506962fca474c2f11685239e1a8834515c923961788b2e91c74bfc4ec48dd9a463c0a466c3451f9121262d7884924bd192e36883490722192c9c087b4906f2cfc1b38ac0905704e404848138a564da2408c25504f91ffe3008599086e16da3ecc2c5242d15f60e0857c8f5b070441b857c8337092c0cd4795802617da3bbc52307311d460f0920e8bbf167c37486050a7e1ddc3d685de8e8342b4374c24923e91a3601d81f70ea119be3e28735015918d623c824f037e1d02316c0d91f69160e2fd82908afb150499c450b807a4caa079c519037615042b740a7814e41a407944b381d6121a23cc24f261d11de35b8a4088a316842f943118c7e115a182c1e724150b4e1e087d908ed0b2e222828fa3e208a63b6873d017d053e29f802b03a60fd4402413b8c7e121a067ca3327562bc200ec4f709f217c2006c01d001a055406f881b073e423c1a080af02ce04ec114828f05224f6438187070f2a4b6c97081f3060a033c1ba86c32522220c11f86570b52053c1658a3313ee289c5218a1d14260eec23883371f950b2e6518ce9164e330466e8cd3096e4bf41dd910c829f27dc81987ef0fe203542ba85b9225e20ac36a84d50d9e053c4d44229827605541cf80df02ce0074006908f0c7e18d43148457268244fc25284ab014208a437c83090d860dfc2c1907b047e274a114c2a90596238c4fb92d50c9d04ee0aa839f01be059c00e800d0966206c84780af07020dec37486eb019e115c9a0913f094a0f8402d809501420f240d88335045248f4154813b059728ac51193ab135904ee1e884bd09ca1fbc3f980d50f9227dc09d83bb08de3c247fd8fff1e6e0fe40e388ba855328cc4d993ab148908a61488707062219bc361413b935e281498b8a1a819f037c228863f20aa4e4c243870704520aa429a906e803b055406f84b3073e00747af813b07020dec377868d0596033c05088e4859705541cf813b0702037c00e8f5f06f61bbc33a84af094e15f48478461001a09bc1a0804f02ce04fc17282cb08f2204434c82d30c5a052c27187f70a1518b634c8a33275618b2169c81105f2415c51993ab161d0b2e17280df0d3212cc473866d1026364417c8c60827705542be82cb102604ea165c155073e037c0b3801d211e1144165939282770e7c06f81550afa00747af81670b021a642c182d10cda05541cf80df003a3d7c2c08167211e1144006858305a60cb409d87ff1e3a407c0e38dac902741940a592e68fff38948128f491e3a23346d6457d803a055406f8f5f0afa1bbc2be801d02aa037c230839f015e236434989b5143e291427387ef01aa4c5c50546ed896e))) (q (q (ReplayFast.packedGroup 6 0x87656f8b0f07ce0d2c8168afe8217041c1488167136610b452188d92466121c1bf8fd8820f17140b081071ec226cc21683a102160c341d6836d04d239544f088dd1e62220c10e82351e3e3f92134cf61175a093446e82551e063cc496c8fe682170e847b08997099209a472a881b0c5a361c0858fc9075a255418181bf242a3c0a085c34106da0e6c90a810b139109a61d08f6104d23f241d683030f3d09a61a0836d07364abc781824d037a2cea083c16105b61714137827f074a1b5c4cb8f9f07b6041c40d862d1b0e0e744aa81c303b63c0c3e08fde820f0e7c1d28f9f04de1b5c2e2827f1caa041c4aa8bad04ba09a47988fe704623cba3cfc79f04d2098c9e8479f95be498c5f84107a05a041c7818263056a2ef21cec39d24ea129c74c8a3a8f2b42a4831420b84161d3e0ad89f88d3b47347814643886a3f922fac79520b512161278f02885731ec5e79215215e2d7a1d4cfd11d7637fa1bfca3308e22172177c2ef0bea3f9c1acc3590ba60ea21accce50baa2fc216dc2db14850bbe6708cf10bea3f9c2ed8bea85b712147ec807114650a2e0dc8f02841710ac145820a8553043403d82f505b63122105c20b06fd023e34582ef1f3e1c240ea81bd0392023a105c2a902be082c1ac869d10aa4b0c7e4874f19322a643cf8f610c862d6484f8307192a4ac46b48c9c8f3f0a3406f80e516b239546c38067178a32542f592c88e9f1d3c7b0879f213e0c1c8a7865725623f4442680930ea616e443a877119b921d63b88cd3077633a2426caad264a2aaa3cfc79f26fe2d323cfd31b14c91d3e137828914920434537469d8552057c105835919f633f46558c93154205145e786fd0ea616e46608dff0d9e1d3a321c2f105de3e7a1accb1b161e215456f8ad305123d841388acb213e0c1c8a78b1722860d62105c2a902be2bc45238a450416318a154c2a906fe059c89c8c2510aa426c77593991ec1109e643807b191d0d7e655807b197d0bbe16486431e050a2e145842b05de213434c85fb06be3f241c1917706063e7c0b081630dae0e7c4b781b3089e161c32b8fdf25623f445198f53028a145c1d8869d0f3e493c368816f0fb621d488e904f0ea61d6433f86830f3a216c87e8427065521d655586ed15691a7667583bb19a90bbe145835f15e2291c0a281610dae2914478922f19ea2fb43a987590da21e7442d8d0a851710ac17781630515190e0e081b5037e3f7c5948ec28517058443a89970b0e0a2c321869d13ee3f4451383bb1465265e0488d87132e289c03389c892df02446c381d5139121d6344870922ee16142648875074a3f7c9578f611e0607045a643599ad22c82177c161109a29145238a7705de33cc64786cf06b225bc36b88dd17d929de1b88fc902c60d744f042ef80f60bba524c1451d09291e64c807b1941082e982820a948b2e5c5564a13a3fa3c0a478d3ab19be326494d8aac91bb090c123824911b921561ab8eb4885b29149d58a32885710b40b0842a885b2bc41bf842b02be28cc03d8f1f1fca29142668acc885710ac216884d82c626ca215c42d085629222e2c5c510aa3f92215c163148e058c52181631426058c67d8a3300f616bc8c98fe51086451c5228689225246ec298935b1fa210ac7ec42ef990e0d64177839a885b23c42168b27160e2c8c7a7884d0f6e4dec56f48f1885a292479d88f115322aec55b83470d9e1b6453b48f198c204344788ca3028a38f2478c07b0b5e3f944788ca10d1244a429891bb1fa213247a9d2b919393cee64c8aad028a0d1c0868cd90ead23c692f9171012510b65878a4919f632ac65e8cc1192601ec4789193197e3f944218689228e44a42988dff085a3f42677c5192721327e7f28bd18d3a3f42510c349135128464d58a2106c30d845084afb961216bc589408f9b0e3b0c0478f0294930dfc79d81630b522bec5098a49148e26cc5e88a3295f733c464f8b2319de493c57d4f4f964e464c58d4f3b86fe3f940b18f1e9e6f05147fa4f2f9f3e3b0c9cd81cf23fa361a78fca47146616bc5214cb3809e1a3242ac85517111d068d585331e62470404d87411fcd2e7684686e891e323c46554a5d955a29745cbc07b157121565ce85af172d0dfe1bf885497a3464c9278842875317445f243a3a5ca307a1cdc3a307360ea21d1cf9f07463e5a42ac35f1f911fe63fc85d30ba22f2a3fccbd119650ea61d48fc88f2321543c887f89e2f3c5c5d785d117513c5e2e985db189d1a3e34782a1216532de14386ff07592ca60c88d8696034b3c5808af887cf0f9c65b8b2899b3336413a8be091bb3f9c46e8e549937078c3224bc5978a02e464d4f09a7762d32065c0b3019625d44384eef87a20fda4b1c9630ec53bae4f0827113913aee21b8fe49d6b0dec7e4446388c61d5241cd17f06651b8e1a388388dbb119436e436786ce458201bc0370dc5067e0dc819e927f4b9c57a48c782e2231a23bc513127d0e9e1d384769153145c4544701812e1c02452c0e31149243e015890e927b10dc49e488381b2220a43fc02d10fd016602c93029d53146499e45e38bce178c2f580b30a1d3a660718f5e9d2308148c8417980c205e224dc36109353a3e17a8a5688c71f4c2314e8b85d62b8a2f2c73b017d169e2f282210b4d118e211846294830edc5204e85868e1d5a721c5c91b353906059847d1311) (ReplayFast.packedGroup 6 0x3e7c7c581d502de222411180f9214d01ae07a8dff1b0e009c02a8f6100ae1184076816302b6057c035808f1fa2422476181cb04161d8c83a8727015a028c23780052699082e8f08ec2811f17ec2308f6107e210cc6538b151552052c81c8ccb1902082c0478fdf03b20dbc9de408f8c32161c91e8b63199a023c1aa8fc884173d8432393c923c637a45b1406b82c63d846ff806b17a20fc42198ca717b209d4664406b9ec237fc7f2860d086a2e640358cc881eb01547b08dff1b0e03d41058fd9090e18bc30e85fb1fbe3f9c5e880fb83b2475479885a307e6145c8f98809101a1d743938ea9269e3b0c72a823501f5082e6ff82d517a103de121847324fd03d66ff8d87004e01547b080571fca09a407a8fd9090603dc7e890891d86072c994876320ea0dac72a881311f503de02b8d8704d2009c1dc84370a3a288c056935d0e6a3f7c38d86230ffe3f9a07acdff1fca10d44ea8a2300d709041f880f480ab37fc03580f700aa18c431b810b1fbe3f648a581471fa1015607b85fb00d637fc7f2820b1fb203a431e862b09063f7c7f3859900aa3b0c13f812480ab07cc01d808d00aa013c22f427f9bfe4d540e881b310563e7a105cfe508c2087c13f80db1caa025c1058fdf0c8247f478181471fa2422476181bb0e01051e1f7814684ff087c7f2827f1fbe288c1f78125824a3f4213fc21f041718948d68fe71fa200cc28e8107815a41dc35140f780d637fc02b81071fb2087c07b410781d2121a07bc0e5048501ae6ff8d8700d603dc7f286310c6e042c7ef8fd907ea041c144828d0416051e219851723b9041e6c386371fb218c47ef83f50c3e3f9c2fd8a2308663f448448ec3145a474a07bc5fb1b0e041c7ec863d0c563f7c7f380f70886120c144828d01c6395404b814704173f448448a94828f144c21b93a281ef16647ef853f0a26361c02b8cfb19fa082c7e890891d8628b499491d70b6a474c3ad87630eca10bc8db84bd07da1f943f387ef0fe617742f0856d0d5219e436483872566128c26b80f70132051a105c5990a7e144c013843707e64c8c4af87bb0816456c3f28815101a17742d9856f0ad619e40ed865905f1041e21a810714460a245c84107886a17ec01383f507e23f7c7e8862521123f9c76185990a3e207a035c06b09663f62035cdff04fe042c0358fdf1b0e041c01380a50e5e41c483393bd1fa242244878ec28217026c04b810b1e6101ae6c380270a4e48449e08f311e06026c023806b1fb2121c24080e30886395412c80bf0e721cb41b5406b80ae01ac239846f086628a47e8908904162d941408b9280d7361c29393c11e06011c9088f31013605b40138057014a1cbc39590670e4a090c0358fd12112082c27780df1ca901ae6c383b107e20efc111806b01fe3a0a13fcd871bfe015c7f2826904fe03ac7ec427f9fca10d413f8fdf0c120fd4664427f9fca10d401380ad0e5e41c4833887f1fa242242958ec32782147c14591d084d3121c7ec8435048728d423a8a22843f10d42198fe522963f4210ec435086e3f642048fd08417361c7618a2d0372149c9e08f02833f0ad487240f5a1123f4206bcad7177e2b8202bc74f041603d4248805680b72a241748bfe80af27e410e8af100ae016c46c80d7213e113c8a18fd12576310206bcc2501ae3c247b040d7a05a035c7cf870902be067c0758fd9020e37fa0cfcb6705e22ab2083c4350866327a06bc26f05923c0c5d6800d01d639547ec8dff04ce3f9c9b9861f0c86337a02dc057205a2bc44fc835f02be29141548c6280af2bc410e89f9070248e40cf88d9247a179c2f5805700b60a342c3913901ae3e7c3848fbd21122a247e882e9020d035e172821d06820e443d780d517fe4b7c98b405b967e3e7c0af831280af0e0491e85eb11b221b45e78c7b196202e472a842b1a460a342c38f031ec2090c798832d20c2087c7c580d70566015c02d80751f3e12c410486b3030e1dba0cfcaf113f2109c1af819f1f3e0ba4175815f1571067e4fc815f0629042e8ec8e54820f321c6468c8281eb041c105810b1ec237fc0b1819f04d20b9c03d80f504fe03847ec8433086a0bbc7e88fe5050a14c484f83c684ff40b47b0819f1caa09fc126824704aa3c0c7988ac51fcd09fe13f8f6081eb042c7b0810702c609a4173807b033e082c10e8dff070203d40708fd9086610d47e88fe50a620bbc14288d922510bbe5f58bed0c1e11c45988fde85cf336465542db88a64142142c35f04ea33b207ac20b1ec2058c0cf8dff1caa025c13f824d11ba095405a8f031e623f9c82d832d21be002c03a8f8b1b0e03b40b7802708f60dac1e4872f1d063f4407a83b1001109fe9638bce84d32c8c56f8275161d067e5b68b5f197a09cc5e7410b820e082c2e28285043a003410581070b8a0a1410e82811bfe395404b810b205a0bbc22180eb01ca361c022802701461cac39b80bf033e3f9c22e8267094a12b42558c5b1e05067e81682b1033e3c0c168855303060cd20cfc2591e6208cc11881831fca3b0c29e851f033d042e2e28285043a39541408dff0702057c13480eb1fb2042c6e58259086a3cc41198fe484d317141408285179e0b9c1898f9e82173c0c90b92af094e1bba083c20b020e042c7b088af1439042e083810b043b3f2410e8269205a0f9c96542699fe2428c1af93b51985)) (q (ReplayFast.packedGroup 6 0x3ce6c3853107ca03ca083d34f233615ba079cdff02163b0c01380a30e5e1cac8388725210a243c7ef80f31caa1f044828f0281e718c49088f311d8637fc9a782d7036606e40e78fe71e063e7c86685470b864f149da821480d7015c7e8805507ca37fc7f2806b081a102401e91ad043a3f647ef860901e6041c3248a35010e4292083c1f3214903ce7ef8fe51fb218246ff8ec301e63c0c08382410c922e62083c1071caa036c0f390c9242a3ed408d818a81e706ec0799169271d041e01885130e02041c0dd8a131fcd01ae7f280571fa201546ff907d1b0e009c1f28ec300d63d840e5932902db1d8c084d0750e4e028c07cc00500d901ae7618d87004e0f940358fd9080e3f7c516890f0ec641d41b58e55114a3f9c2fe91d280d73b0c28f8d87004e10d408380ad1fce1cbc8389027036628b40dc8f2f0a56189486685471e060314355905280af015403583e501f204246ff8f61043e3f940c784151fbe145c23080330762015c1148f3102da026c1218e5501ba08647f386050492167c29f86e90bbe1dcc4059067100247cc2b583c30cfe075c32d82f88487026c019836b0e5e1cac3b590850afa1ba478180fb1fcd08a601d9092831f3d846ff8fd9086600cc0f280ad09d6145c3958fdf210a486c0c78f30843f0f94092410981f201ac0848fe50a6608dc92a410981f201ac02a83e51bfe08740848fd9082a3f7c49e840b102a14748ee8477012e3f9c4528e54821324f420588150a3a4774351809b012e3f9c7988e550462418207cc06b1bfe00cc02a83e51d86149407c8fe502123d840f28fd9082a3f7c75481cd0ec61d9483a87e706d647cc72a8fe701ba086630e919883cb00cc2199159015904266ff805500d603e47f2810b1d8614941f291dd08663f6431b841508263f7c95b8f3102123f9c0f2804f043206cc0e881bb1f3e3c0c86481a9059a062a10cc59f02d21d6c85490850e8a0864781825f03ce432490a8fc905b2062a0f2cfe70a4a37fc0198e5505ae46143b94109914a47f472a8f03037613bc3ad816881f300cc1f2821d021101ae6ff805507ca01ac7b08d87024a3f9407c803303ca087c7ef81d90a2e08a4397836b01463954002809b00da3cc4394823520c21f9c8f98fe684530764405872523e601b45ab8fe7008e39544188f02843f37fc02a806b1ec20f946c380f903ca04947f280330c5e1d020f2c3e5024a3f9401983b91fb2106c21980ad0e5e1cac8339085078213ac0c78f31235616247fc418f8136471c10c8f03048e15340f190c91ca90496019812481f337fc7b080331d86072c0b492270ec600140f2406b80aa01ac0c780f90c6e4aa207cc23701f1063e6ff803300aa0f947f28125886e0426337893c81f30ee4843841a80d7361c6ff803300aa0f94761852500d63f9408580bd1fb2042c07c8fdf121e1d6c3b1908520ea0dac72a88a523b23f9c798800d0b3e3f2412f821881f3042c051872f20e2476c0d981b9039e3c0c7cf81090a9a03143558402817b10cc8ee406b9d86361c0198437127a1efc3e28a2d03721cd4781836b0f82395202ac06b024a01ac02a8f611bfe02f407c818f0485082e04b857d009608a20c7c03b0bf6082c7ec862f0c3a3f7c7f3821f0e5641d48428783031e3954027826901ba0232134c1b303c2121413e418f8a660b5c12a8f3104fa08d40d9818e843f14fc01d803306d6395402780dd011a06cc0f08f03049e028c8e5827c841700cc10f820b0e5e1cac833908504d23f7c28b83ef078109a630c921b1fce3cc404d86e8848703e405e8dff006601ac02a8f611d86149412187630eca41d43f3836b041639547ec80dd0c5e18747ef8fe7039a47cc05683bb13ed090e761852500660e6207cc0bd1bfe01ac02a8f6101f246ac79882431fb2039c2434243813600cc10581470e563f7c842808f0dd23f9a07ccdff00663d8476180f90ec641d41b58e55041646fc7ec420b843e02b207cc1691d5206cc0da8fdf1e06149c67c40bd9bfe00cc03580551ec2015c7f2851d086e02f47ec80f90bf6082c12180dd08fa02b472a872f0e6a025c833871b23ba0ab43ff85b723ce166c3f787d1088e30f2121c5fb1fca14747b080330906090c72a836b0e6a1c6c3ff8fe70c4617a47ef87510d39090e01d804f11f607ec046420b817a3f646ff805500d609040738fe5086e275a07cc0bd1fb237fc7f284370a3a01547b0803300d6121c06e80ad1caa1cbc39a90710e361ffc7f380f9011e3f7c30591cd1e0603ee0f091fa811f151c04740f987323b0a05ecdff1fca10dc28e8055006601ac08380ad1fce1cbc8389067127a0fbc7ef8547032202f207ac24d017d02f67b08ec302d206cc0da920f1e05023e0fd90b080d701547b08dff1b0e009c07a806b1fb2023c7e890891d86072c0708e552456082a047c06b1fb2361c02a8f611bfe023c7f280bd0bf618bc30e8fdf01f63f9a05ecdff00aa3d846c3806b011e3f947ec80f5004e120422180bd23563cc404d80a30e56421439b86e91fce114c72a8045048e02fa05ecdff1b0e009c7b08ec303961494813876320ea0dac0708e54811f0ec47ec802700ae147421b80ad0e5e1cac39a90670e4a421439b871b1df20ab43ff8fdf23ce3f9c3f7862301aa120422184531caa011404b8713017a02fc798824d04a23c0c7e481ed0f0e) (ReplayFast.packedGroup 6 0x6d677d8f51036a06fc0e08eb91af206447db436d9126225c011429d88ce120c2e888210c210a1e28d9096834f1d4c3ac857510b644bc2468495097643a455e4161816611ec4c4404982c6012207bc0f713f105760c38185034d0126024815c81df1d7c54d404993f227fc2e380ef0092058433b87ef01aa277c4f44049850e0db40248cb702c219dc2e187ee82c30a740b0855c853b0a1c1b68049196e05844ce8999132a18dc4c640ef850e171c37d80ee82bb05744d2428782ba18ac506862b17fe18ac30f85c700920e1431686310c82300414386ff196e0e0c26083411a5619fc18d84e50fde1aa436486e101aa269c4ed864d153609540a082611ec23c941968f4b0e2a0a72320c4c109ca1fbc35486c90c81190e08080ff001119064d3876713b518de36486c70ecd18c60b089908c5b18ac30f8c068c5727e40ae862d0c562bda317c159131d18b6317862d0c5613040ae907315a918b6315862c8c5f187c315815d15f118b60b0815d131518ae366862b0c3f27e40b085c702ba0e8431685c70d9a05741d0861e8c5b29ec26084e50fde03545718b9f0dfa2fca30fc9a511de27b22fccefd1a96073c74e45c793fa0574180437d8b5e0df449743b789be3cdc91743b3876e0ed420b4365a53e0a960118331054a20e2187c30f16550c5e0db8d40861f44cc8f1904c861711cc4f9430395e24c54631404982ba0c2c0b1830300920c3c4f589ed062e27e2187c30f131d0c5e47789a4861705741858163060327e40a589a4859f45f47c7404982c601244fc41a9835606a42808b2c8093057402442bf9c421b4c7124049857e2bdc15f83b3062e0c0c0248163149e294c33d89e680930c0c02492932266058c2e48b530982293c4f38a390bf2293215fc92b07660c5c181830100920b941b28163057e052c4e642bf8cee1fbc06a85df021a052c52882cf13ca1b241b482bf0a36493454d8a3f0b8e292a2fcc2730ace24bc239931087670c5c18090e686cb4a1418bc31706ca17e41d98163136d0ece0b184c1076517e618b81290092252218bc365062e058454b431786ca17e4316804905ca0c5c1878a7914ce187c55f462d82c2297a2fcc04907420c5a1b2d16d074217e41b2816300920b9457185df137e130427287ef01aa019c4ed8a0f14060da428d9081249a2a6c6008a070b8f17242e3436582c617e48b683a1009213041b28837233a27421b2c62b13720d944d1462b98e628022fcd16d061e29ec8b6830f0092295c531830f07420b9454885f914e10c5e0b083168c3f065c1b343659e4e0d943a4912a8bf3044c3c88cf68767294c1d98a0c8be34c349cb45df898204342eec71f0ced16de43880e10b6d171e057906a823311cc08c8846827f2dcc2e3813e86b72b94571835b15f1171e00a88ec8b8b4c4427245c3940227ec28d89d88b6b16f42d385b48b6f140c28485f11311138627084750ad24c422dac1870a1d0476986929f023916ce6f58c448b3f175462a459b9c3a37c434d8e248b13176c36e448388ce4f2a1b0c48306c1128e2fd84a2817b0fc405e44a7a5da129a1b8c02706d502b60f080ac81df0dc4077444d838e23d21c9c355072509b6136877b08990d6e878835a83df06ac0f7456f9086223c4254393913a0e4a2b6cc750f6a0e4a17ec329092e044417e83d88ad70d445eb454f82ea45bc0ab43fd80ce11d42b483fc87b345041ec450b9bce142c7c1453d86aa2692289cd951a2a10dc6d4450b886e3dc2275c1bb1a95135e7a68fa50c163e8a259c6d10655089604f8224894f1a7c81844a38ff2285a248c78304f10d861b089aa890b043413a83510db213543ab448386aa288223bc7cf0b724bc20bfc4dd0d0a44540bf42cf9456019c4cd42cda55e0b3c1668c5a88af00ac0e9844787ea48a4487442b938641ac4e340d388ae034a1b7c36f085501ae166806a80af015c521442f805a22a2216c097043d10ae7e98d8107e63f2a213c03b21b110861db8d90881714bc9b84407882a42fa201c1e30a5a017602e92308493092441742b5856a3a846ac81d31eb50fb60aa92d280bf078c20a803b251101762a6920900be01721cfc553073e060a1e5c03b00a602b434a808c8783188c1e043c3801a3f1a1e0c54705b50efe023934c875b2f240cb8c768343132498985c70bf1017602e81a0873f154c90b81ad002640b42fb439d85d22a0a1cdc1b71f390e1e77f8f2b04b63f5a1bfc37f1a8e3bd21bfc37f03723a4c758437f9a6606dc6b5436f86de3f341fa8d7e86df0fbc1f88d8286bf169488f4315884215f2186c5010a9e4e1217cc11d02ad0bbe8338136840f081c2a98fbc85d70fcc5ab40ad807648da054c72d000702a400180ac85cf1a2c18942d9a10a1d12124ca050492091c72942b5856a34cc0ec8ebe856b07340e58d828567220c7e342ad849e47b2154c3e507950a2e11885a5130909a601c8268850b07fc1d2829084ff011405f4269a0e24c22121c0971119023e20a808e845302b4903872e843f00ac900890e843b14749d04219880e4222047c623011d063e2f58a2e82db46a4497406b859e12c202bc6911469015602b8fd100aa142c035405580d6015c7e8853100aa03ce01f906e80ab37fc6c3802700ae3f44035805507ca3b0c0798f61039605b476191e11bfd0426013810883170dac085d2c116ad))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cc0bb82e505d223e409193b6832b1a4c0b9817706f2048c171416d847601920b2c16310c90586630807398b240cc4fd87ef01aa056c5d78af300e6305437e816081ff13dc403407393f601cc0b18c2680e727ec0b0807318b102c614d931680e7310c0398c01029631a40589137025e163461a82f10cae0f3c5a740b18cee1fc43e787ef01aa043462180ff02022ebc1a887d50c9a313c269815113f6248c49080af0162441c05a8009076e30d2039c31b09b2248c490834d00e62a2c26086770c9a0ba400c87fd0fde050c097839501aa4c5c14d8c5882c3057c545407382be27ea010c7af0f6a03543ee93b102a1007e008817522dd0066260810d05d21772008c91f00e60044010801f003221a40a5815b06d901ce0398928824f0d4c87540b382da2c0a039c91f024e02cc0398c3f12f6259425e8160824f247c05981950b9221a4093826f00e605944b0897309c222dc0cbc28100c9059625a807302c22492059c12710d202cc008816482c3065c0ca85c9024e09bc434892f08e61fd44128b030c2a019414088d702c225a42b488c0832b049c434898901c629020b2c4c9220e036c96e416190d202cc264847b02c20ecc2e4855b1631049e27e80730a1216fc284801f02ca08f4117886902be056c0b2824107d601cc46b85b70d1206541728127129e25cc4b8888111461304350412791ae01cc1da80110042007c00c819725f20c1c492812704ea1ae4285419787d624320cac86900e605942db8689047a084412083eb032e1bdc2e4890d10d2235c0ad80110042143400f801925f20bfc4888073124a247c23984e70fde1fd43bc88250456065458c422b8022008400f801904ea09ac58183511159065e281801910d2059403985b706ea06c40ad815f0d12049c12080110042143400f92f905fe08342ad86b50dde172419e41658a12007c11583a08197358c1f98f6c80e70df40b2819700e621a446b8975015e21b406583eb12a6227c4a7836908de467c54d43eb82c621a21bec07310d221b40b1895c82cb01cc434837d110a05944a9437d832e01cc059886911ae21b4065847d076a0df49238165070224ec4a7895108de3fa41b1889e86fb21a4039816310f9065e039886910be058c4a6407390d239042e4886d0196217c0398967114225ac329896480e721a443684c300e6057c445407389860e1443488d706a601cc1be8e410b9221b4065819686fb0e14261886911ae0d4c03984bd1c82172443680cb08de215c8c488730d0a491c44d41979146194c61f407389ba02cc43488d71c82172443680cb08fa0ed4010801f0a06006444288a7248e18dc4a1837d03620e044bc897102261b9424483bb096e21647828fe90e22065c1f580731b11130e43488d712ea02bc72085c910da032c262862d06a6130c4538a9b0eb2216c37086378d922602261c86911ae0d4c72085c910da032c0088021003e006426184e50fde1aa437086c9115918b643488d712ea02bc43680cb130622c41a88a9b12ee03542378f0e898713041aa8c752476216437085c91312290423080af0986138a315c3ef1b19126e1488f5c874308f4032437d92861a144c1433d923e24944888119126108fe11f806580ca126c5354223897e20f2032c0651716088c19e837d1706130427287f5104a18ac1d08b788c572e2489985c917062df45c390bb170a4174581437d9706052c1be433d867a18ac5bb433d867a2682315cb83098218b4272433d96ee0cf45c193af06f90f5638584e4867b4ea45bb422393a62dd48a88b791706130426c810f05d22e0481990c10fde1fcc3fd80d50f1e1d2c3db918304464d8419e834d206e4c5c1ca81430c5605ac1ea829a82d705ac0b782b887ab233c9e688c28537011407f80290f1e122408786430e2e1cec3c6819d049a18dc160419d8eda01143c780bf05361f8416083d503390a6e3c6876d0d021a1c14d82b9033b06fc0ce462b9706088c5c0833d22d645443158b8320662de43f780d5021e2e1c5b88ded0faa2dfa19ec15b159d088e8a88b8102b62b3c5c184c116f240cc3f9874b230603fc174810f218200a43f780d52072221c81b9317067a050c02287a1118a2324111463785721a0414d463188fe3012316c7ef01aa1bf45b8462b80ca2e2a1d0c3a1170d151644e8355072101960328b8086fb0df456744b382560fe2032c0650937057c4e9443b88de43521fbc4b509ca1fcc3a587f10f9e21142ef8101008a203c00483b788de0eec39780a308750196032837d82b6274a032cb8322a22de40328acf0ca60df453685db14d10df65c184b509ca1fbc8a88b7901aa04345bf87d516e101968a8816706fa2b3c5358b8322a22de43298355096a13943f9874b0f921fc43e787ef0d520354086927b214e2dec46488c516fa019424e86830cfe134c0a1814108de0eec32783f707f210e428a8063254a1eaa1becb83096a13943f7915116f22b3c329928d0b924c620bfc4b506f9013636484bb09120ba41b3817f0ca22e34885804d0a8a03fc0808143106a4ce2112c6c906aa12240a2849b0fae0cdc1db93470f3a0894259461f866e1e5a2e8c6570da62f6a2e3cbb9208235222e1c17522fd15766d281b91e29125624a8e8d04c238a224ac26704b638aa210d3531f0a4074307901685ff039c06c842105fd0e0e364856f0da9) (ReplayFast.packedGroup 6 0x53405781110282050c22180b70bae276478b82891766044c23f80ed00c2021c47285de822719dc3f8857511aa23445d281011755044656a932f17462e9c33b87ef01aa04341aa814d09a649342e4928d015e27643f887cf17524b245d28bb308de2354468811108720eec5d541118b5e16642d887c70bc1008611181110042044c0a58bb11bda2ea2089c14b0bf627641bd8bb10d121be491e85c9173e2e9c1d78deb09a2044c2328ba509ce1614384847f0fde1fec80982e50f1e1edc1ca91cd05810dee1a0834d0aaa300a010c11104460fa41bd8351017200842ee8443029603bc2868bf9227219cc5a3437b82220e142f4822307d20dec1a8814b09b64ebc19b8fc90a121be42874509951a37b454244db982e303c37c85eb0de90fa61a883e91bda136c0778bfb150a0ba400c86770982193493b91830ffa0e543f7814301aa4c5c26082e91226245418d835109b20a6c62540ef86a202e42ee8a8301de19da26dc3e91bda057c227c9f30bba27d21f4c14b1806044c1c28c450bba31441f480af173627f461b828908fa11bc076815f00c22a34253902a87d3052c2ee8c5106a24c5c01080d50ce61fbc5a88677146e2a346358c36822317a4111814b02220cdc1f490bb25d244cc87c8c510b9216ca1f4c14b089e305c09f8a7d021a19dc3f780d50faa37b460741118bd2088c0a5811107d2043433b87ef01aa1654227cba121762ec21f4c5e9044604440a58bb1027e29c2088c14b02220fa409f850e87d32a346f68a850bba2a0a088c35102964ebc33b84c10ada48ec3f782710b82035432b8a9b022242ec97490f88223305c0888b42844717a41118af50df22b541f490bb027e2b949d388e714ae1b3c26085c12772195c138844f15850fa656a8ae3247a37b42e48aed0a120d2c087867705d21fbc3fd878f0f6e136c5758deb075e0fa2111c5e90a7617ac98387f10b721a6411191330c6d14ee2f4869900e60e14320822306ea40b489992e30662188430d82a1134a178c577939d0cda43cc1dc853b02be468c0c38e8f06323ec2111c69915c624fc11146418bd24c1c3f885b90d3218de572893f0ee117a657b85e918a637b463745e9988e2ecc2eec42308ca0d4405c85dd02a24bbc24f8448892f13949e9849721f5171e25e8cd0827f42ec09f417389f205ca1f5c60723a9067e0e2819e84170934105415d82ea0572157c2af07d50f2e0d283ca86db4c341b645778172176c2e3446388c62a6a1f0c5e907c112366c38dad0da636a2080c3bb098a123c246810110a115660c2824087c30f842bb85588c5b080406d82908427011c109847882bb151c0ae42058d1608122fcc7230be31cb41b845dd81aa1fbc3aa87d32542124c84a45c38b86181c30690208b874054300901685a70fbc019851708660b4a2deced107e634fa2ddc9f714320eec50d41c9839235822dbc3ef0a2e07922dad201204d06a616281a88af7251c2bd81d31d3d169e842821a814f00cc053459181c2059a2bdc1d9128d08ae11586f68aab1be49da454f82be2a2209fc15f027d126626092ea86574ebc53f84cd02be44e409f92af168a2fd41bd8f0686531be4848429980923022088c30727c5027e36786e3028a0d1c25a9033110e21041ec87ef01aa1e6c24c859525fa0ca4195809f0222091c14c8b4b2431143e0af89fc8a1b305c6288c45176205145e042df896a1304543413f8d26046c89c84cd06121be45498709027e0b7a284ca5702be2692283d2d90dd60e7a282d2c1077d140e30b91a909c513f62aa912e80cb4b140324011802201921dbc3b700c90a96152806486cb0d9403244dda0b201921dac3b500c9130e94f806487670ecc03240498092019208ec11d00c90fae2d3806486db0db40324215842a019219ec33d00c90d9e86d8064846f08dc0324185830a019211ac23500c908c61188064846708cc032422184420192157c5bb00c90a26144806485070a0c0324241848201920c3c18700c906260c48064847308e4032404d821a1b2425d82e9205e0d9c333804d0e8e0faa112c337055e0bc411244b781aa1ebc33943eb837e04ca1e7c54d12d90b6685482d882bb16941354011802205721dbc0110b850a9600882a486cb00441b243b5802216d21d9c0110be10476008811c86fb00442a742f980220be21b6c01110710cf600885bc862f004474842e3802245d208fc011023d0a8e008857a850300448a6426b8022143a011c011004508f6375801c84770f942c8422b8de61a243834205899a1b0a0f7cf491cf6122c79e41958bf21a5c0e1831682ef0fcc22641738a0e19c20b2c24b089901c60f4805c80af015c038816508da28ca0b2c071146101ce0b28909123648e44808073126a05cc8af889282e748e44808073126a0d2448d815910ee13040b983d5125905ce0ac887702e60bd44934073a472240448d807302ee224a039d239120201cc48d81710a0a24b4115814b0dc6187c43b892704de0b9437c913925ea07bc45a4177832a056447c887726c224b2039c073010748e44804073925a1b3c039891b02c2056443b84c126c2139447c87ef032a1aa449a9267069205dc49340739236224c115892d0dc6187c13782e500e621dc13b8865116a020c102422b868e4ebc48d417782e6048c345926b060e22d446982730ba60a8a0b9c15910ee)) (q (ReplayFast.packedGroup 6 0x44c0af8a89123a24641aa800f00e60a2462b84bb009a2ffc05b8577189a11f415791bd01de03b406880af0cae2a6c66780d504d60cf43d782410f72061c5a640ef88fa043403080d90266116c721874681a32a2407680af1536069c1dc83bb0c6230ca00dc4d902be008418d800f0036034416f80ef09ca24cc49b8a91180e317c3f787fb05d20d3400c916302621edc097839502860a6a077c0ef01a3006c0af815b001e2be452b8ae309820d3c8ce8af68037056c00d8af701a217240ad801b001e2be408087ef0d521b2458086e081a3056c010808b0036003c57c815f14ae04043fd87b70fde1aa403980b7160203443dc8aed158611f414683e10b0e19142d48af70706195c667833c820340cc57740d182b6003c57c80b7160247143648af68037003c068847d01de312400d8c5481df034423e815f01de2a0c00d8a8481df0d54068847f08fa118427387ef023a1aa48748683251a366c928814302821fc42ba815f016e03bc2ec80b5186224544898c3d0202312a08ec11d016d034609085c902be056c00780b7160203445488653027d03460af80ef001e19dc32687ef09a605040a18d9b026224cc49b8c4918aa02bc14480ed00c225f488d8c5f0bbe0f4461d82f101a104fe0af8a868243057c0ad800f1602048405781310fde04fc24b8677151d04fe33b8a90826303549468a9b15210486007815b160202dc0af845b05be13943f787fb01aa1aa43db80ef122a244c5428c4b187a31543dc90a7153649ec5a484d30282050c24e828901a203b40438c30823b311c2ee8c528117057c0ad800f01162a3457a8c7106aa318c63a923b10b21b8433b85c90fde4a34057929d21f1022e0ad808b0605044e0ad8af08117056c0a5800f15f22bdc58091008043057c007808b18ce0084045800f1522056c57c809301aa1fbc33b408b81162a24010815b15e217ec62b822518c9022e01086d102b649a404581b3001e17ec08988951122295c2608aef20660d6c9bb87ef0fe21fcc57a86a90b721f2434583070dc21b7c24e867f0d064e9c57b83d9108221ac331859915d243f42e38aea8227457c010408b8042056c007808b0226057c52b8a91028a0d1c8ae41138a9e022e010815b001e022c5788af91586130493482f107aa2bda045c09301aa1fbc33b809301aa1ebc0078b4d18ce1ee405b402182b6003c5728c1b1826057c53e84c1021a49dc33b87ef251a02bc010811316860bc40458133098e302a089cc0d001e306c609815b15ca2f1c0af8a7d004219dc3f7928d015e044c605847f0261044e0d98c13183648ec1e281430282134c63a885924f6127447f89031822034623786770fe61f243f8857509820fdc24783bb0965022e178909c8043057c53e815b15ca003c60d8c13113a2f1c137828d11d20e5200dc5dd016d003e045815b001e0c0c0078c65001e006c0108587169a2cfc178813f1511008600d82e50df21a2400782bb0d7e2a2402d8657217602dc6098771066e0d144218fc901aa0de40498af080371be40078021027e42ec05b801b18260de419b88cc8043003c010815922722bc40688ded189903460078bff169a02dc25b93c68043003c620808b001e37b4626815b00422ffc578834d1512034423184c918650346007808b1bda313421186890df2056c37785c917fe2bc41a68a89070a03442318a9b18661d5438487d30b960c4a068c00f1bda31340ad8021801e0084578408b801e27e2010c0b9016d006e5448af124e6304a007c1130042056400782e5011644d415e80b700360344260898e81a323ac1ea89ec8117003c010815902260e14039812306f2055c0458ed512820af4816913325d22dbc1508319058a188449c82e3009e061c104408b822627fc0108379001e0b940ac808b066e047409080d107a9048626084bf1519047637c88cd016d022e08989ec801f044c00789ed011603461a280b68117006c089800f21ae044c0108159011613943fd87b70722034417482f5023a0ca44f5411d822627f2068c02102b2044c4c7408b897a130425f8a81151a1a2440e401b822627fa00ac2e90fed003e0108159022627fc01082bd06ee3b5408982df09ca1fec3db800f002a445c37b85eb0bce18846f7801b209a0c3c0d18938803702dc1bb8941070a01cc25381210556006c27d89bd040e083401d811d06ca013c0ab40158fe61fa415e894105260ddc76a8385095e19d4349924102ae129c00a808b12721fec3db87ef0f1e17ac05b834b05720e541278fa68117300c25c8bfc803719b433987430369003e1bb89411daa2dbc37884af095649040ab80150036003c06891b5050608c42f5808b137a0c440ca411382b6008205bc9d9016e057c53840b7975a4cbc5d189d90cee1fbc06a8ba7016e024c0a6411185060cf40b6855906f902de9978ba3022213040898bb509ca1fbc354815b15aa2c0405b927a8227044c0a6c15b15a9044e5d0811109824cbc5d184e50fea20943fd87b70fe61d2c3f788d511a201cc0a4814b00422ec40b08113173e44cc1ba85c917660ccc19884c31606088414f82a104de09dc597830705fe004418b4113821a035426084d905d2460c00c834d262e40dc1ca80450052133c0a081430e2e08b439c819c822329c40af89d8816f4cbc5d186770fde0354086814906aa4a34926867f0d06) (ReplayFast.packedGroup 6 0x976007805c82cb01840d9803f1ca203ec2ad81c700423c044658f2d02ca02da116c0eb1fa90596130825904ba3f8478093c51f8d03ee07d81651e0103ee0a6822d01f609940f18240845b00fc7288f5d01f63f8412a800f045a3f6c1328b3d039a07040ec81d71d823c046c28f9d0ea213dc15d422d9eba003c1388f01045a06f47ce80491fca1adc3834271801e100c120422d807e39440258f5d01f63f848f8876d0e4e1cf40a686071faa039c6c28fd5007e39447ae80fb1fc209540078dfb012e4d3c05f83e5088612020d2cf9d0d6e069207dc00f02ca3c041208403048205947808f5d007e39440078fdb01f6361402281d91bf603b41d090df08f642247e783f30bf24d320c6c60f029905967ae803f1ca2093405b403f81c200fa0b1c1bf008e093c0c6403f9fca3f546fd803f1f9e10cc06c8d8507e2058c06f83a1014209047ae811f001e05945f08be317b22f242368607083609dc5ef8fe10a5a2cdc06491e90a8e0a0c2ac82a482cb3f546fd803f1f9e10cc06c8d8507e2058c06f83a1014209047ae811f04e2181c116827304ea3f847ed8b5b23d205942a382830a5a156417342719faa3f3c2198d8507e2003c6648cad083609c420180030a0a3c0201fc0df1faa3d7401f8fe10343181c0a6403f85e60f9406f82410a7200fc1d080a101b2047c00785a523d201240b280c907b6068415285470bde4c4c38241a18dd61c340d0908a82cb037c1d08dfb01b236147ae800f20a24dbc86f85471f8e3c040b28fda85e7037c844824085cf032415242e38c763f9216ecf01049e1e5423c426b837e0764780936d1fb502a6054872280e701cc135411382262712160cbc3179a2fa453a8bbb26c22f9a15ecd8f086e3662103c57b040d067604d819c857707dc21342b9812e0aba14ec29d203a406c3008f7e855f00c42da42ab892a3b9a14ed3571f0617f43058f84852706e478e428da016182c80340c38186362c7f483f31fd9030e0618d8907ea3faa061c3f10c550306060800501850a26334865e8507169438642659eba3f6c3028fe0845b18243078f5c8223044466042258bee1bda111c0790866282c7d5420989822e52103cd7323be34c2102c309040907d60fa86090c063b820faced70bfa3b620f8c50109f60a240cb858e838b2974557814b14b506d6014802d1b7501a60138068834f00cc28e843720f106960f183ce833b009c05141758c761adc97d415d86ea44cc667815d066505b605b815384ea05360078160827f0eb45ad41338d9216bc14e413187e6145c9ca842e825b170c7c18f850bfe3de2091c341265a0d5a090c005244d047e0b8817502d9047618388188227270c23789c88223052c589410386c2487450841019dbe3a740e38d4081fb1af417386be81df3a6c76e81c71a79034686b89fe819b07c406640758c5e263c068807513d626940b0830b234d034636483850db614f42b780d10d160c2400781610e061b0432b82f681a314f488089fc819b07d436240c783b61e9203fc94b1391008e7ce81c51e0100867ed8d8503b63e72007c023001e30ac0078023004201fc6168c25019a02dc0ad815f15ce29fc0a5867718521fbc6f690bb01aa30849e38bf480ff02dc0118021001e1b2403f847d184a30842c48c1e80ff008c0078c230046003c36480b7184a031c57383690042307c9b18c21029630a403980d117ea1a2c07784c90b0a434403f82f307b6047c25840ef801e008c3648c25018e2b9c60f814b096a02dc1b493631842242c48385fb183a0e8c51b846f226e193c3f787f3251e198c32e80d50d521f24250849d0d061b842e383f90b921764014845b21fa1f8c05780670e32054c0a0810281a312d424480b706d21b240118021001e1a146399145109e29fc1e8846f19ae3072066c023001e30940078023181202dc0638ae706ba052c61480cd185a1be419540cd8046003c60480c722be2b9a063c15b0041013623290c48047058c010c00f003701244f7400f8046006c4ff800f1402218c43380750bf627cc01089ed0692457c19b93770ade26948bd864b13fa05642d885ab05ca1a2c4c7886b0cee4e2c178826513e21fcc24e867f0d0643f43e485c68043006c01189930036003c500802313fe27cc01089a524a2134c3f787f1251a366c3e780af0b9202dc5aa844f072641ac4f8935113ee4f6c327402180ea006c02689fd0d16003c500802300e605640918373209a263c05786770fde1fec3e886a90f6e02dc22587b913ea26f41f080cd060e1a3c16e829f0041013600d800f140227fc011804d2201022e6298337181d01d6011800f003601d203ec4c1171e19da03ac9f7096a28044f5908313fd01361a980b68047006c4fc402186da061c088401b801e006c633801b1882006c089815f151204341aa808b00423194364804d05ca016c1788b4d18ae034403a80610046195c2a440758036057c544804d025a04ac1788b4d00b60b94010808b18ca1b240898355001e03440438c330776008c32b86ed034e1f6c3ef8a9b1b361f2c05785c925ae4a74626402380fa01d42c38073103202dc25284a90aee03f462680c700450346045801b02be2a2402682f1169a161c146805b05ca008463286c902260d540078073041e083405b81a50aee31341da847d199e195c068404d803600840458c650d92))) (q (q (ReplayFast.packedGroup 6 0x361401f8f5d025204d409e81591d02267c014814b0a8a058c4e689d11e021a241849042804700fc1d0803f1eba008401a8dfb00be3c042a1805d00d6394499c80970ed21cb4011406b805e32ca02fc035007600fc7ae80210b9200bc0f08053015a4a2402f84cb07ca10247ed82651f9e145c8f987e70f0a2044728801f022a256a02ecdfb007e01743b4872d00d6394404b802280d700fc01a805d21521df47ae824f1f3a00ec01085c9005e013c4418fc7071609ec13281fb244901767ae85431f3a00840cd91f11f8e220c728403f806a08c401a8f2d007e07cc0ee8d8500b23c02011c0230069016601088bb013637ea011c0a30066473c7e740218042394401180351bf608c4796805905ae1dd483a8097088a028c000889880b33f540d9803e80473d740d980231b0a01647ce81d7037a3f6c9058f0080b300d40118d85057600d40108e511eba008c6c285c9005e14b47ed8265239a3c04029868c80473d740ea81d9037e3e747ed8f010a9a07b47e381b3018a00842e4802f009206a419881570246040a010c1b300463614010826b1eb900860118d85036600bc01087c11e02070c7ce83a5035500860118d85006a06cc0178fdb0042071c78088cb00b206a47968fc7065e0c8412f89dc804706cc01a802f01fe37ec01a805d00d606cc01782311e5a026c7ea803b1f6a013c0468f0111fa1dd483a813900463f6c2078fcf00660292035c02f036600ec7da804f011a132c7ae83a1003e04544ad8f01038206447ed405d9bf600bc0d9803500763ed4027808d099610542028fdb00ba3d740eb81c11f3a3c04035921480bb06cc01a802f04623cb404d805d01ff43241e5921480bb00d40d9802f04623cb4027803b011a10247e784151fb60f94780802311fa21bc3b98fe305de3a0201ac0ff006a06cc120803f80ba041a01ec1391f3900d6120803d006a150c29f817a806b37ec07f803d1d8200bc01a8fdb0c7a1f041428f01007e1da43ae91e0807f3e7401e81651d8100d601a8d8501fe3b040178519121e1d943f3803f0ae20f9409d8fe4807f012407f8fe50d320ada01ac0ff007e00f407f805d035a00d47ed41ad8c7a18b201acec10a3200f401a8f9d00ba00bc0be875b21520a440f38f0105b2089c1598f2c806b017401781fd0b063b04740803501fe06b41f284151fb6146429f8804835b07f4017882a83570b8c148417b9fb61f0478040ff82f63f6c07f8d85007a3f540a6800f0c0e3d7402e862c82f73f540bac6030299053e0bd8ec081ff00f47608061005601447ae814f0f8203fc7808f9d06fe05ec760803d0eb642a40b2c2270785053e7ea85c91fb63f7428c814e81ff01447ae802f05c60a12028c26f048100fe31f8fe4807b39447608dfb048200fc01e80511b0a017431e802f05224b340d98f0123e217c43b44051848200f431e802f04020174148403d848200bc01e81b301fd00f601e8fcf1fb63b040288d85008a0fcc9134051848200bc02881e701ff017407f4107805e03fe82a8fe480a33b047ed8dfb00623c0467791f0807b3f6c120802f007a01446c2840903fa20aa02ec3ab1fc901466fd842d1d8100f67608fdb0a3237ec01882411f3a074401e8d851d020744018812b12c6417a01ecec1005e00f4204928b064a3c0201fce511bf6025c2e4802f1faa111401f8d8500ba3f6c7ee82d31f9e01447ce81d102ca3c040f380fb88b6271a028c03d005e07f4028845b138e06ec780895b081a4a2202ec03f1b0a39446fd8fd5088a00c404b83051e02012c0b28267036e02fc7ce87390e5a01747e780a58866029202ec40f02e900fe7288fd5088a37ec04b85c9007e3f6c07d852b00ba0f9417193c11e0206e40b240fb9bf63f540178fcf05aa10cc8238a3080bb3f5429580fb036606e478082e300b903ee72884450b9200bc0b28f0103d210ac02e403f8a3214fc30181d307ea041a017c2711b0a03ec0d580ff1fb600bc760803f1ca201140758fd51bf600c422341ab81fe3f6c0178ec101f6074c0f840ff805e08fc76080fb051e13dc27c80ff1b0a098c78081e9035606b4009822f045a073c7ce82c9058a0cc2116c28f01f600fc01780ff1b0a14ac7e785111bf63b04018822d1ca1098e07d803f1ca237ec0178ec100620a3c288852b1f9e03fc6c281b9045b08b41f8843323924d3a07fc02f1d8200fc7288dfb012e03ec07483051faa3c0407f8fe102ca0b2c1cd40ff807e394407d83051e02012c0748fd5051e14ac7e78dfb005e3b04018800f01fe110c17982631f8e08f47f242f38866025c05f89170e710b2e147852b1f9e37ec07d80e91faa10cc1828f01007e39442e48267088a2f7c964817582ea3f92147c0fb032e03ec0f8803f1ca2003c07d80711e0200bc7608dfb012e06e41478fe102ca08b2147c02f1d82003c07d80711e0206e46fd803f1ca2433c1f28fe5269e14a43918fe30eba4e7a130c04b04ce0a3a017c02f1d0105960258267059500be07d80e501f600bc0ee82611fb637ec0b2803f1ca236140758fd507ea4d3c39187bd277a0b9e83e8fce805f3c046fd802f02ca00fc728809701f608c479684ef215509c607280fa82cb03ec0b281f181ca36120b2c1651fb606cc1308f0103863e7407d82710d6207c43354271a14a3f3c07d803f1ca237ec04b8fe30a4202f411642618a5a) (ReplayFast.packedGroup 6 0x32e20e5c0490e0d071e0248cb48383012466041bd809232ea0dbc049198906b60248cae835701245a241a980922b1a0d2c04916c1067e0248a9c83370124551419980922a920c7c049154105ee024831882e3012461541678092308a0b2c04914fd058e024870282c301245ea415780922f220aac0491665053e0248bcc828b01245e7413d80922eda09dc04914e504d60248b1082630124587412380922bf208fc049161904560248ada82270124589410f80922b9a084c04914b1041e02483808207012466340ff809230b207ec04918f903ee0248cbe81ef158480c4085810a00fa069c41b007d033e1a880b908da175441d815106464bbc24f84d3089102ee89f803e814b012458185c90455008e011846a812301245e9408d874208e4044c5330b7d00fe01f814c802b0054870403f93e2022401f8bf701220232050c34d26f102466198091069a017c13a8ba4807f00fc0528c3a807f00fc050814b186500fe0508c390562024461980bb018a302c899837524720cc4199829f054217242d2808d13e2130c067827704ea2cd4183801105fe00fa067c4c1016630ba062c6e3068e051419b86cf0c3e09dc9d787eb01aa1e6c17e8594817701246198c390bf60244383902d192e1b8c13a8bdc8143028457440ad8092059a052c0b7014a02360468a80814b02840a68ae9190a30ca050c15b13e102460248c1c811b057c4f8408982b62ba203fc049205a4ba43834079821e0ba40b09029261616bc26984d502861ebc3d887b301aa1f3c2dc874b262e1b548c180b500d7122c321843f0e5e4cfa034c33724be09d41c74065809230a202fc4c105d248d202ec2752291016678a83f31e19015e02480fc809f3c8c0988f2080970124612403f832e01941108316807b012418940359eca356c1f98f62805f3ea47d7843700f100a66d4901b038e3c62011d1130fa900060248fe5005e00a40d98023093600d40ac802903663f9401180011fc200f47ed8529007e36140df81cb03aa3c040d28ec0807f3f8c0178407012246b47ea83e51f9e14840f28dfa807b00bc0e681d9038200f2011c0011fc200bc31486211eba3f6c0ec81c1039a008c01ecd851e0202b4760403580523f940008fe1005e059c01a86290c423d740118fda806b00bc01481b313de058413b849a80533f940008fe1005e00f47ea8627005227044e489c513964e243fa882500d2184a014c02f00023f847f2803d1faa00d472886270052059c24383e5025202246c2806f0e461cb41b88dfa807b00bc01481671fca118401e80f700fe015c22a858b0e0d00f601780291fca00047f086290c423f6c01e81130ab20f247e789f70b760fbc2db89ad1446289c9258653031e289201ec0011fc23f943108fdb0bf600bc0b3812907ca00f401f89c9019e02242b98d84807f0f94094802f23ca02246c28573029626c423289ae807b059c09485eb18d627bc4e489d100ea273a014c159005100d6313919880533f940008fe11bf600d40148241007a189c3108fd51fb616dc173403d805e00d47f28029048202b4780803b07423d7408f8dfb029200047f0803d030e07ec7ed803f1ca2055402780a123d224e415285ef0e0500fe04b804b049a02ec2be403d938201a44e5402980023f840178629005205c401d81f31f6a4d9c39982f8805300047f091fd1e0237ec0178ec100620a440fe82011f3a053c7ed875b0a3242a41578005012e067c01440359bf600bc7f280011fc2361401a8ec1048218a401e8fd501ee0f94084876323c100f60008fe11fca18a4013802f114a121c72883e5031500d66c2802f131e3f94740812b1f3a27dc83e8fcf09163f8c357866c80530174728402383b2075c01e8d84804300c41144001805200d4017803f1b0a00ec0008f0103c202b494490c909960f2c9574001806a00fc6c28021005e000411881f31e5a096c4dd40019bf6008c7ea80211eba181c127827d0f021dfc3b5872d055a00041e6403f9bf6008c7ea8021006a009c01f8f0100b23d7410983e507e242247e74059806a08c402c8f2c807f00a46fd8023004200d42e4802f007e3d7411881dd0f82432479689bb242a155c12f80d31f8e017c1bc85db13a1017e0118fd5206a3f6c01a82d305cd00fe01480231faa008401a85c9005e09bc30383a125a600fc129805d82aa3f1a01fc9bb1936278a014cdfb00463f5401080350b9200bc7288097088a098478080291b0a011444c8f2d04623d74303825504fa26d413f402983c203ea011c03f1eba00a47ce8021009200bc02f89c107163f1c0118f0100ba394412a89ba804700fc7ae80291f3a0084024802f00be270403580231b0a37ec013824f008e058c174819880d700fc7ae8021009200bc02f89c100d309d44dd405f8092017c01789ee80bf00a47ce80490046361401f8f5d004200d42e4838b1f8e017c13281e31e0211e402387690eda1cb43938dfb005e0dc40348e5102521f0a02fc03f1eba3f9401a802f00be18e40f18f01049e278a02fc03f1eba00a47ce838b1f8e008c6c28021005e083402e8e5104aa3d746fd802704fa431c1b5405d87da0e82014c0231b0a00fc7ae8021006a172401481f903be099416e4029804200bc02489c105ca00fc7ae8461139200a44c784c109c61fec3db839104a626ea014c021005e01244e082e50046)) (q (ReplayFast.packedGroup 6 0x72a197c165066e2a3a195c00f254d0b3e167831f063a3ca2194ce651cc217f473143179b4e18246d1431383da175409d431186361372182c61d0a664702154c60502990a662a3823a83af09f40c3c00f0be506168998022825718040a6411d8c1a0532045c60b0299013e197802380460a62024c27d00360c12011c14d1826013c81987fb0f6e0c44011815b072e4e9c609804f20661fec3db8049261602da027c0490622304c260815b03ae2c1427287fb0f6e013c0a6404980460c44178829880472d0c011806118260c4404584c501ce036460684e5029a304423788790fe6303c3e4831308b1008e5a1811d030e06140cb802320de30645a18299029a0c5c02483070116303460885af077600047d5838d1ed9013e9858bc280470a6408e82350b522d0c0c28049030e065c18b83070d16304c188808b098a056c34c8c1909ca1fbc3fd87f5029a03543db882508ea05b4932861315ca156c2af810d016e0d44011930b0ad62a6c05a88991a9a0aa4095804e823b2d0c0cb82410472168c18b8049060e083c2c386a48117304c18b82e705e630440458657023a0122045c087062e0b9c18884c102b613f414c814d15ca02dc1dc856b019e034c00d808a864b11cc0a64323812e190c39743218b5e053218bc15b062e304a18cc5af24b10c5e60b814b15c90126024829885a709f400d845c809301245f9412ba0661fd441284b5025643b42c685d10da60b4c179431387a2435413e404998260124188c15f14f90c3e2fe814c85d309f4184405f84fa1172024c14d00be0ba433b87fb0f6e4cc40ad82b10252236c56c80190091017e187816d00bd0c3e0a6815b02da4d841a1801508e62c72180c2f304fa00fa0dcc27d08b1006e180801a8103020400d4087810e006a03bc07700350216042801a81d703ac00d40e381c6006a072c0e50035037606e801a81cf039c00d40e981d2006a0cbc1970035036606c801a81b7036c00d415b82b6006a0bcc1b902f101a61a2806880bf0d3402f408b811607ca15fc2bf1bfd06d601381b486170f941e3403f883e00fa184c417007d0c1620c803e860311ec01f4087810e00fa17fc579007d0bf62bf803e85f3104c01f407780ee00fa17bc3df007d0bd61ee803e85e7132401f415f82be006a16cc2d91b3d0406080855d03a613aa140c28122650bbe2fd81ca85cf162c01f40c98192006a076c0ed00350b8e6a983ef07ea3542170cf3f1e720fc46aa4205883600fc17082e3040a357a171c3ef07ea3572170c41b05c200fa14ec29d1ac90b867b98d6107e23daa16ecbf9073a42e216cd01307e6400a16ad01b039f36a41f9900a837306e474b8edb03861adc75941b9839e06e478986b71ded066e0cd8c4c85a70fcc28140759c0e3434708841b00e9094e12a82531535093e71d824f1c8d0b2e6f08f7b086e3daa103cdc51b5e15f46de41b7829a07cc54293cd17f5066e0a684731b39044608881b6826b04d43a6819a839336944bf8ede818f081c0638947039234ea162c54b0a8e1172160c8ab1ff90ade6d083f12009030e06180d2856719f401f42a5866e2d4a14ecf7d07e63dba14ac2990523012c0b28499021d032e0658f7a851f34a472f83f31cdd09d614e814c80b301646a5422384ea0532102cf6907e63dca0d1c5050005067e20e803e81c3038400d40ad9ab202b47ad40df81be006a0b5c2410a5e01f20aec63302c5056651e81628237388c73a82b91dcd03462a081bb234102c60cf85af033102b61f98f56814b350c1f98eec813f106c1b7803e810311fc01f407587e600fa00dc9f713f20a44007801b20661fc43e787ef01aa12d44ff807510ce27ac0a6886313e602dc4718223206e4c5c23981590b5e02cc28184390282050c05a853f0b9a145c1de407d84824ab411c401985d20d3425d84df22c640cc02f8c7500fa00640a187ef0f2603540b580b080eb003c4ff801b014a02b409489f900ea280404f8657003627fc4fc80d1051e0294056830902361a2c15984e50fe216e43b882a506ea0a540d1829f224e02041d9409f803627fc4fc80d1051e02940568309099a1a2c1028a93235e058c4fb82b302ba027a068c9f9014a02b4094801b13fe01d40688a00856712d44fb40d1851e003c00d89ff014a02b44fb84b50566027e06882a5013e2692159c30902361334345837505c10a9600d80a501a228544d4856b13b90a4605289a4851f27f4052830082b31b2c32e817e814b006c4fc8159131e02940a686770ff61edc9e680b6814b27ac00d80a5051e27e44ff8159131e130400791190b92053447180b313e50a3e007816300a9029605b89ff066e27e40ac898f0cee1fd4412828f13da2804007814d11c60dcc05289f2851f263c33b87ef0d5211a40a64285801e058a13fc4c105e248d213ec3db007d09ee00781ca818b118423880ba81430284062422389a643dc81b402f844600ba024c049058104460248110827f012409f427780921642115c049045509d602484a284e3012457d426b80921602132c0491911098e024890a84c30124483425f80922382117c04911bd08b60248958845301244ab4227809231fa109c049195108060248b0883fb012465541f3809230820f8c049179507b60248a9e83d301245ae41e780922c2a0f0c04918f107760248cb083af012464841d58092) (ReplayFast.packedGroup 6 0x34a03fc55b077211841f780d301ca01fc139818d0a2e0fbc0f28de280ff0fbc28b818d02ea08cc0f28de5046a168c119855b077211841f780d3031a0e2c1a583f1001e0dfc13e830905e601fc13d92811de6379c75681bb08661efa1f8c34b07de11841ad81b906fd051e04d814687db14c41c540f981f20aba0b1c531072e02ea0a6c16302990bbe177814c86bf0d7c0a64299853205320fdc1fb02990416082814c82b305640a6421d843a053211dc23b02990a06140814c86270c4c0a6431986320532194c32902990c5e18b814c82d705ac0a64287850e0532062c0c5029901f603e814c816302c40a6408d811a0532050c0a10299033e067814c80bb01740a6407980f20532034c06902990226044814c80e301c40a641f583ea0532146c28d029904ce099814c87d74e240a643e98a060532115c22b02990dfe1bf814c86fb0df40a6423d847a05320bfc17f02990dee1bd814c816702cc0a643e58ad605321f0cc8502990dde1bb814c87bf13840a643dd8b8a053208cc11902990f6e1fe814c87b347bc0a643d7890605321eac48502990f3e26b814c86e70dcc0a6436f86de05321b6c36d02990d661ac814c84e309c40a642db85b605321e6c51b02990f2e553814c879311040a643c791ee05321aec35d02990f164a2814c842b08540a643c3909205321dec8f302990ede1eb814c876b4dec0a6435786ae05321aac35502990d4e1a9814c87671c740a643afa1ba05321d6d02902990eae985814c86970d2c0a643a5a4de05321a4c34902990e8e7dc814c873f21840a6439da4ca05321cdd25f02990e66869814c872f47ac0a641838306053219ec33d02990cd619a814c872b173c0a643938ace05321c8c5d302990e3e2d6814c871710040a6438588ce0532152c471029909ce304814c849f18440a642138c260532100c569029907f62b2814c83db158c0a641e988ea05320f0c5d50299055e30a814c827f09cc0a641238c2e053203dc07b026103ee1b191b2813b027409f820102ae084c05c8e3a813b139c3f780d50fa2027407d81e903524f1c0aa40fb89ce1fbc06a8803021207b49e3813a813b048c09e81e10172093c8cb4035854a00d41c6809d0e7e0fcc7d0407b83fa01ec07d43839e323c3421b8dd682c71bac0b143819f0e3d843698f8285df1ad4177431b85ee067a110c31b04410d7e2fd835e853317ec14c41fb8bf607ea0d0c31b034105662fd8158847717ec11d42818bf64812011c281004505ae2fd816a80fb17ec03e408d8bf6023203cc5fb00f102262fd808880ff01fc01140718bf601c2112c31b04490cce1998022845717ec115437f8bf611421bec5fb0a0d08f62fd823c86f717ec59240118022008a1bcc3b700450dde2fd896c86eb130c01143738bf64b621b7c5fb073d0db62fd840286cb0c6c2fa42db8bf60b6a1b0c36d00450d762fd90cc842b17ec10a435b863647a21abc5fb0d490d562fd841086a717ec9b7434fa686008a1a6d30d00450d2e2fd84fe869317ec94343318662008a1a2c81700450d0e8168022830717ec0c1433d8bf6414219ac5fb21bd0cb618d85f6864f0cb401142a18542008a14fc29f0045058e2fd8162860b4aac7ef42e19cea3d1c2748f1a85af346c72283f31c910a561ae80b6803b0fcc68a400f801e0072110c02304420a52167cf711ace0fcc7bf42a5859e3f12110c337034e2a3c24c8c6482f30884011404182f20102141c0e501a509ae9178a0925f907ee2a381fb0475069e18d81a6843341f412041a18342008a0d5c2a50355015e02b817a810309ac040907d043109ae075907d0482090e298830a843b174c2cf421981d60904298807c839710840a6412d825a05320d3d3a7021d068613581ca83270fec24983fe81c70dd401140c785c2034a04ec09d1a9e34140a681931aae038c6ba82351a6206846b980c70c1e14641578d7101c2025c68e41a1813a353c0718d75046a064c007852700f9038e0c98d5701c605320c9c1a1013a353c1198d75046205342ff86091aee090c6b940e38c02182c6bb821d1ae5027610880e30742027410e82391ae6355c0a6860f060a35c2079c3350045038e04e8197043235cc07182191ae6064c6ba8211047e35ac6bc86d30b3a14b4682809b034e03cc6b74219832635d40a68609034303ac6b84193832e027411b8d051a62026c01880a30e5e41c43bb8d7901c6064c6b940e38a5235ea04ecd77013a35c4071814d0bfe180c6ba8d73046e0682071c09d1ae235dc1088d571a0a0fac04d81b30dd21dd483a80a3004a0d9a04ecd77013a355c1088d050472026c374877520ea028c0198d6f04320aa46b9409d9aee0844071814d1a3a0b5c682809d0eea41d40518031006634c46b78237043235d42fe8d7283430a0c10881a1001e341411f809b0a4e028c038872b22f23512141cd31006234120d0c1a11aad090e6988d750a3e0874312854720a2341401883990ec641d41218d1d08a635c421a8002848734141218d74843b355c68283271aea0e84120821d023a35c210ec52d1ad6151c31182db1a3a025c6bd82831ada0e24128833d043241d46b78783043a09e40d9823a867b487c1b58d6f004a20fa193c6190a4e4702171c09b0a4622fa16bcd1d1a9e0b5c6bb42e185c60b82167cd7d07e63f020e5c327009f0b3c027415982b2)))) (q (q (q (ReplayFast.packedGroup 6 0x39ca009c2d901a5001e073801301ca001c120886f20fa03dc21881ac8027039400980e71c32001c09c80d91cd2007480991ad0a4e400c019921f0e5e41c401582351db61ddc80c86b102f500ae2138238803b001411c85330575004e0738197000e07dc1018239000a404a003cf791c32001c120812d202a41f404590032026049429681fa800f001c06c8e68800f38640038edb268a00c491640079c323de483e82350076400c7a0921f048e41d43c1827903660d9a002c01700860aa40298519039a001415c801300ee001c70c8e230102383c0b4875b0eba42a43bf857d0056375c702833506e6154c071801b25020072003c00500a6010c00b80070072020403f4039802e08cc11a804300a6001403b816b000e14640e682b91c2e0b1c3ad875d21521dfc2be802b007101fe119823502d601dc02985190086073400282b90b4601fc04a81690eb61d74854877f0afa00ac0c58dce812b07347068dd1062a0b1a03fc233046a05ac03b80530a32010c0e6800505720cd41b9801b0dd601fc7008e0d00560914163407f8a32073415c816907e61d743bf802b01ce342203bc0530a32010c0e6800505720aa400b8dfd1bee02046fa81690eb642a42be8dcd066a006c1f980e71a0d004e02985190086073400282b90552005c03b80131bfa37dc6ff80811bea05a43ad875d21521cdc3bf857d1b9a053419a8df308860944060834704f101de11a823302d5004e02985190086073400282b90ab601dc172838d0026166c35f806480ef01dc02985190086073400282b9002e0b1c00380130eb61d746f890a90efe15f40158dd71c0a0b241b2407780a6146402181cd000a0ae47128013800a010c02981cd0a32005c2ad922302fa1d6c3ae90a90efe15f4003802b007205346e780e7002500e66e98e030dd60dca015c38904a209e2009c233046a0cb4009905b23f2083c183827a800f073428c817d0ec61c9c91182a91c2a0204705803901ce0bac6894005800e039c00380810086014c0e685190552156c0708077000a0a3c01583f3121e36d43b082af0f4e02541968e4d06720e240a68e568057001c00280e10102010c2ad828f0552014c0e680770a3233fc68f8ea9055e1d8404a87a702ba0534373822503023482002c0430552014c0e680070102038403b851900360cd40158cff1a3e34647548031055e1d8404a80050f4e03440a9832d067100ae28c890f00561d8c39380f900da011c6d840778ab6349c72e8e6d1b72048410f40078b46156c00380db0086014c154823301da01dc75487610f4e168c00b855b0486027c16c885306b60e2c11e8181018501de2d180170ab60fb403a40078b460fb40218053039a146411a8233002e03646db8e59055e05ac0038e670b26389a029c235002e01fc02980e701b238ca029c07f00a601dc04385a307da010c07382a9046a005c76c8dc31d9a47e490f87ad1d2d014e2d1807f07da010c1548235002e08040fe81771db63b646e18ecd00a63a5c0dd80dd1c6506ee06c807e831708f41c540538b460fb411a8ecd1b8600cc1198ebd00a60dcc82d91f90dd60ac40f58ec71d660e2417d87990f461cb419c836b062238ca0bbc0e700fd03be1dd866480ff010c154823500fe080407780810b7a03840bb833506e6110c0c583f310f63b4c6e08e3106d61bac04b80450e563b1439b8251017d062e68b8d331a8234dc68086eb243e34d483a838904a212420bbc281088605dc1f98d171a02082c69641779d2a37041058e3081df01fc11a85a3002e34e41f983ed1d9901fe2d1855b00fe036e1f680d280ff010c11a82330102006c070807f066a42d406d8d171a6e340469680dd80661eb41b540db8ab621ec06d8e391b5e38a406e81771c61037612583531c5d036e5ab87210e4642a4396836b040d01fe1548ed11a7e38dc6e4803303b2062a021c2350466005c0218ea700fe03840408ea51a5e05ac7558dbf1c5a0dc4397906727ae39da03fc233008608d400b80e71d4d010e0218233002e377c03f80e71a0501fe1198043002e377c0408ddd07e6074c913804501c236ca021c5a30466156c03f804301b608cc03f8081012e037407780e11c89037611981d301b903be04b80050ab608cc03f808101de038416b40ef8466489c06ec0e11a3502b615a8d59015a3d5c09082ae80ff08d4119816b00fd036e28c88be80ff146491180170466168c1f6807f0a32036c0738e4681b708cc06e8f77117e001c2c98e7c80ff3da406e8e44802f063403f80170466168c11a80db07da377475285192446036472240db802e168c119818d08c2156c021c3ed0409005e0c6807f04e6005c10c8f6c802f01fc11881f504e6005c7048ecf0a32010c06d91fd1cb63c2c04b81bb055d010e13984610ab607946c94017832e08c40fa8273002e371c0728d1108ae010c02391f91ba9005e18480170a32488a00bc309012e065c11881f50b4a09cc2ad8e79267e1cbc39280e51a7a0c5c1fa8ee3269e14d40ed8eb701de1f648fc837306fa0cc4009801704490c5e11881f504e600042ad8d3d07ea0dc4397878b0e4a4d3c0ed8eb701de1f641be92171d5e3b24158831d23ed0c2611882730612037c71a43098a3209cc45f800508ae037c0728d2483eb05d413984610ab6387c0fa8519244622fc738800501b6115c18b41e587ea) (ReplayFast.packedGroup 6 0x50405a8439087a00cc413404d81d64052023c0b7006e002c1f587ef04f60f3401e8c03068631c201ec321064a0fac3fa882502a6084c1ca812306a21fec3db87f10b721f3c3f780d521c603ec33984d309aa050c0a080b5087210f436a83b100661484051872f101620b4004857109e603ba01bc14b001702dc005815b15e9002e0ad800a8053069c1de400b864a4d243f885b9000609ec087839b064a4d243fa88250fde1aa425f832102a6049c02e83af0166048c2e4855b0726002c745834315f1002e1d18fb3032e006c564400385ca000c0058285016e056c0af8025804a009c0148a871512295c819870f075500a60a9802915e22bbc1db84b515c602cc2e4818480530c84086835107560eb418c87af0f621ecc3da84d3028603543e7874b18ea054448c891d18ae02d425d806b20d9009e0a98a8318822bac2608351246900960348a8324e62baa00bc31b07c60a02009c2b500fa08e41208511000a37e472782b91d7d003619084768017000c13d81672172012c192832102b6043c130826305ca479c3f787f10fea03543e7882500160eec89b815f087201340b284d3084a177c85392f300c60f2c32185e4801742e4025832523ce1fc43e7832102b6043c35c86b705ca057c0b2812f0bbe0184005804d03e6006c180400ba172012c19291e70fde1f440ad810f0772122c02482b302fe07cc1e8923b22460d042e481588007002c009800d0006005c0128233004e407c76f8e1d05c63d0a013c017032e056c005800d0006004c012834b04de0b9407580df02be015c01e817b00aa1294179820103da06ac1a18215023611740ba822306b22c049904025a0460c14772851500a1005e00982410026003400b807d047214440028edf1c3a488c06c8e6e802f0034009807d047214442988005200e3b7c0e48e1d0042488c2198e6f01c2404a009c003001a002c0128013060a3dfc2998235072e0aec70e8f43203a369404d8b9d0339004e005800d0006009483e80130a6608d404483970576165c0e580270052005c7c3402988c20aa47118fe71e8e36ac04d819d03b21cbc395815b0e4a4214037821b02520c7c110402789ea0aa49d64013804a41f41c0818d01ee004c07381ce80270afc83e900b0066009400981b303ee077c2468f19003a068a009c2bf074209d41b7801300523c64246804700da00740544025a0fa08dc118830520160afc7a28147009d004e09c82f900ad000e006800b0b520e3c190830504e6022c07b83810102000c11882bf0026009404d91dd07e603a424640259e621b4c7a44013a01e1b4c7e84003801616a4006830504e603dc040808b07020c8415f80e900061234397907120ce243c77c8ed2801b002c00685a90642004c1c0811d025603dc12080810a5a07e40c883a106aa30fc08b835f05320122009c00d064216a400581ff002614b485290d90462009415f8c3f03de2b443959085035e015419b90b88027003400585a9057e07fc190815f01ca000c0bd848d00aa1cbc35d80270da641c47749327059a0a4a006c00b0026408c0068037070208c4772852300a30afc06f92231ce500de811826f00a207e48528e892016007499a400d8026003413783a0801b004c00583810ab6003401b839d18820a94027c0eb01ed00360ff800c806f004c00586991e8a408c2ad823f057e41f40c8809b20163a242468521091600dc09b80a7017a059c27887bb0786169a009c05506ae16842d185270696156c00983372172012c192811907d61fd44128123009e07e41bb823b226200b4111404f84de08e2009c3570b4603cc19982c30026057c01e403b8aa239f2018c09b117d00b600d80ba802f379c7928e7f1ee2026c09b9069267d004e0fc81ff0471002e005866c801b057c0bd400b80621abc02a86af0d6200b401d86a70d66005c186800b047e004c19e853506160204180400b8a6e033483d927920fa4a5c145800b004a03cc02791f903560034014837b01d601240638431078e016414782590155005e357802d0076005c83d823101e6056c0d040178d621abc35386ef047e004c29a830b010202ec05b8105043a005c80e40138d5e1ac43598197002500ee072802c802703ac16684310026034c08081e916cd00e6024819f05ea061a016c02d00630cac153402d848241f435786b110de1acc13a830d20f605cc01d8039059e022c7438f9302de0b3c146808b1b4a00b41d8803104ea0e8470e82db086e0a3c0af8c3f26762a0c022832280731abc35882750d6600e201dc6af0d623e0c80d818d202a020435786b110de09d4359817305aa0c3401cc1d7033d00c6102801301a6063408e82b6805714bc1c5401d8742090483e850b086200741468e0f201614b4095900d0782023c1af8e5f0a26110c00d809706e2011414c872b03c61cdc07a8382803b090483e83a90862142c1d0801d1c42022c09583211c3a388c296835f00360eec14c81f91f5a0e340de401d848241f4218850b006610dc00e80e101ce39cc2898371008a1cbc3b587250056406c16a81d900d900ae296802b04ba3c62015c1bf055a0efc14c9020803b10dc120907d086211841d4850b01ce144c00e855b03f2078c7dd8f19071a18d412788290fba139c025401d848241f421880e70a2610dc28583a1203609d416a801b066a3c64070844d049a)) (q (ReplayFast.packedGroup 6 0x36a478c82a506e2070c282400f800e00dc007833706960cac1bc839700660ccc07982d1058602dc0a980391f0a3c9412d8ef2807308dc07580df01ca116c1558195043a0b8201bc011000e00cc158833702b60c8400e8e2101d6037c0728399086239cc6d483e720fa0dc47fb8ee5047e1cbc91183270f1613b414b8f94801f00440058321001e00dc8108011001600dc190801d04de00e42ad852b05fa402c1ce83bb18ad00e6008801d0642406c0ba804c806f000c20540338022001c19b815b0642041c06b8ff706960cac1b08e050a22149c2998ff31d96001445f809b1e6900ae20583968053058c17440278022001c192832109ce04643fa855b000a2094000821304de0e241c683ce800f012c0ad815f000e009c14a8011000e044c08484c10051009e00883250522001a010c6890691007e12d82671c7d002600880b9073d001e02581710012059c0088ca50fe21f3c00385a9064a44dc1e483bb0872009c00640098022001c004838b0a620d5c02882f300421a2401586c30b520c940ad83eb0fde1fd43e88825006602340028003049e00dc00f403381d60a0a004c01100a20bcc00380210d1216a419284f90b4205e41a78185068a03cc1a08033005a00240af804707d612b417b87ef0fea10a406a87d1104a007c01c826f01d608dc0cb821300820c4c0d48265153500e6344807d20f6000c361403380220144173855b00421a2400385a1068a16a4192802d02be0fac3f787f501aa2094091824f062600cc0d4825302a900ce00884c107d61fbc06a8021000e0d3c1a080510d1216841a281850b520c9426c813f022a097c11781f1029e04f4086864d1536492c17688030412026414d4027884a0ce43d4933e803f00440898161074a071a004c01102be056c192806101ca03640738087241a0272003c1710022007c07380e1000e0a14013824120fa0fac3fa8825064a014419080091bc6084c6b181231eda392c2e4855b07e60dc40c282f305660c6c39782f503621dac14487ed1de1002600883210002007c07380e1004e090483e80091a4a34446c9803f243d00260088051004e0e840bc824120fa007c07383210012156c0708033007200041f587f10f9e06d493e83f300aa396a01cc2f3007100ce15490091c3e39c46d3803306d607641f9810a8013004400f80e701c2001c1428027048241f41d0815f02b60fac3fa88250fde03541928051049e172451e8341064e014c8028d0f1c3639ac7c883b1006601141b5809704aa05bc3978115027620cc00440538022001c14280270742014451e8327003e038412081790d12020c0af83eb0fe61d2c3e486ad0a5a0db432a866906f20a8c0a7813b02aa0bfc1ed864e803f00440038285004e090483e83a107d61fd44128325003e0c847ba805901e2014c12790110c6a0db478840538ab6014a02cc0110642384c83e8ffd0066000406c8e6300ab0dac01fd2030e61007e008815f02b60fac3f987c90fde1f4406a81130332058408684c1074a071c00f80ed00c206e422c81bd07a210ea00fc16102b6044c0bc8051015e03240a880fb0682089c51e833105420a7c2f780730312007a013c01102be056c1f587ef0fa20c94028826f032e03ac06f80e5007e3434709832104e202c40b081a509820e940338027038d00fe00883eb0fea2094192803f0642048c6cc8e630ab6025c10f8ed720fa014a01fc01102b60fac3f987c90fde1f441928051022606640b081a509820e940e3802707b2019c10084370325009e008832505e609f4169803f0b92009a003c011064a001c02a801d01d6037c1cc8d9f1c3239a419d87a906e1015e0088f331ee9014e16080d28043008407f405180a2056c03d405182b601940a5810e806f1724016402182be0044010813b031e0fac3f783cd02b60422010c01102b6008423082a5064a0e1409881dd021a05141c8836903823e2442c833f02a202bc0dc40278ab60f72010c02700a6009c36d8285000e056c02b80510226008401b4027802201440ad805705e61b6c142800703820c8401381dd003601240b1901480a71b6c142800702b6015c02883e102c2008401381f080a3056c028805280af0044005811080a7047c0ea8287029d014636d8051050a001a028c0110776056c09486db00a209dc040828101d6110c1428e5f1b2a00747078f71008a025c1b8834b0e561cdc05f8391048e40340c18f3c80a300441dd86db00a20a148014051a0fa0c2c27b852b0a6208fc0c182850209011e01f8081033d00de0f3802780221b2419082f3084604cc1eb855b0f9a210c21c86d50772195c4c3819e80430044179801b0092058c1cc4011988e00440ad8aea802300dc85c80470006009c62086770fde02dc0a98351019e0f3413f8c3d18922d1c0718185032e0cc46ed83750bda00840088ea2804f011c094814921720b7401380b6809f090403e834b0a4e3ef2023c15f150500de02390b902be013c0ad8b1b0cee1fec3db8036809f011c0ad8a5a808f057c0a48047038a42e41a393af257e336a023d0b90d3202846204037876a2b72005c00b02b60c0a005c047078a011c0058325006e05240af81350121011e00593ab008e09ec02780fd0686040c00583eb0fde0f34048404f808e08b4114800b064a0c84048836307d61fbc3f880d50f9e438c07d84d30286) (ReplayFast.packedGroup 5 0x32013c00501be116a012c0df00bd004e0088005004a0a9400940258022001470c8025200610c411b82331db63d042928030804b0064007852b000a037c0cb800c8033004c002400f800a003c009c0df0371003e00280df02be09bc0cb800f000200441528abb14ce329425e820107be0f643f98e110b9210dc3e48eef08b9003e000800501ca2d4c00882a50402019c6cb4005801e004c0088007054a090411c85a3000a0d5c0b68f72802706e40078013048208e42d180d906ae034a009c1630481003e83e80070022003c01681b901b20124069852d02da0bbc1cb850a801f00440008007054a319462e864f02da00ea006c2c50475002e02b8dde800700447f48fef086e380a000c00700220c84007800100260064001855b0a4e0d5c1cb85970b46002c0128f590786048c7958237042e208c75e877304d20032012c011064a0e140628be480170044190800f0002000c1ab85a30a4e0e5c00c801300663d6403883868007004400c80130642003c000834b000600947ec8f590466002c04f93011e560e1c77f814d04ae3f0a005c011000e003c00980250642000400c8fd9050a002c1dc8531001a31b401040258022001c00180130642003c000815b054a0c941c2802502c62c7c1ea815f15610096008800700160a941798385064a000c009800f02b6027c1748085163e0f5455840038022004c190800f0002002c00182a5064a0e14179802917c9000e00880030032004c190800f00023e647ac8fd3046608dc7958df71d7a026c0e88519055d00660b680068027004400980e10642003c00083970716168c0758249016d004e0088321001e000429385330a22006413780e701c2004a00cc08101d6039c6ec80ad1d41003e0088007066e003c14280190dd60d342e480030016056c19080b702be0cc4199815302f2009c5448af106a2009402d82f105422d340cb82a31ece010c7b24025800e0a140ad80248033001c19b800f050a08ac0c28341006e057c0158007016e054c007828502b6009450f80188057001c19b800f050a057c0c28003000e00440ad8197009e41f405b8153006e0a14190802500b6139c16f87fb07d202cc3db855b03c206dc01580d901c20812015c45b032e013c83e80e7041a005e22f92bd094a005a00cc011000e002c34c815b1682006401c8acb117a2dac53288b9005500e6008800702b6005401e8a548033001c19b815b168222cc59c8ac1167600645304037802200ce1c2819b018a0042015c4bb00f1003e0038011066e002c007868906861bbc0018011000e0c840158fbb071a00441908fbb1f06065c07580df01ca485c71090151ce6))) (q (q (ReplayFast.packedGroup 4 0x20400a4017802200c4002800b032e00aa00ac00d0032004c00880eb02be09dc07380071ece0904065814d06da0a22000c00f001a004c0048001000a02040088031194a0e743fa855b0086209410985c9002a03ac0af827701ce007c00b80a4802b004c0088ca50fde03541ce800d097a011400480010026010c00280810656003400880eb02be039c463823909ea14cc1428023007a0cba000c34b0032004c008802906fe329414387ef004e03540af8001030a006c0148025002a00da008c15b002202dc007800d008e0082005c24120fa002a00dc02d006600a2008c01b0009001e00e80108003001c000826a809b0af40084035806a001a025c27f000d005600a800680930b2c008402f805e0042023c0110bba001a022c3e5000d01062188010807f4c84003403d8126001a01dc437002100e61788006806f00046454033870a0042018c2a5002100b61928010805700045b440298002338a013c00119cd00960008ab280430004629401986a2001a009c153000d003e0008c64800b00140ad800d80022bda002c005001e006429381970026037c0064013801e004c00c8005032e009429385a10e1a1e24010835c8033001406f8001000e0044002800f0026009c00c855b04de0a942e4815710521f7451b814d17de0d440cb80030a56) (ReplayFast.packedGroup 2 0xe9c1d9802f002e00e40124009800a004c0088031065201d405c804d002e019c012400782be00042d4800d003203ac13b80e7000e003c2d482410026004401884bd007e0b94004855b07ba17241b68661007639141338eec801316a40088049006a0c3c0a6829c8003003400980110012000400783d9002e)) (q (ReplayFast.packedGroup 1 0x8fc108800507a6078405c826c800b001400b802900960092001c15f000216a40068019002600440188007000a002c001804101be03940a680090ab6) (ReplayFast.packedGroup 0 0x16e056c00085a9001a006400980110062057c001808120fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28060 : (runProg 6 (evenMask 217) (s28060,get4 s28060 0) p28060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h80 h87 h90 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u74 := (R u110 (R u80 (R u78 Z710 78) 80) 110)
  have u94 := (R u110 (R u80 (R u78 Z713 78) 80) 110)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,Z7821,(R u1 Z3 1)⟩,⟨Z1034,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1034,Z1034⟩,⟨Z1866,(R (R Z5594 u26 26) u90 90),Z1866,Z1866⟩,⟨Z2844,(R Z7009 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z181,(R Z4092 u102 102),Z181,Z181⟩,⟨Z1239,(R (R Z4982 u26 26) u90 90),Z1239,Z1239⟩,⟨(R (R Z2096 u102 102) u112 112),(R Z5672 u102 102),(R (R Z2096 u102 102) u112 112),(R (R Z2096 u102 102) u112 112)⟩,⟨(R u43 Z3015 43),(R (R Z7261 u74 74) u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z474,(R (R Z4426 u26 26) u90 90),Z474,Z474⟩,⟨Z1445,Z5257,Z1445,Z1445⟩,⟨(R u113 Z2512 113),(R Z6716 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3313 u112 112) u126 126),(R Z7535 u94 94),(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4704 u112 112) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1623 u87 87),(R (R (R (R Z5437 u22 22) u26 26) u90 90) u106 106),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2669,(R Z6850 u94 94),Z2669,Z2669⟩,⟨Z3547,Z7682,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R Z7850 u64 64),(R u65 Z32 65)⟩,⟨Z1077,(R Z4867 u8 8),Z1077,Z1077⟩,⟨Z1889,(R (R Z5610 u26 26) u90 90),Z1889,Z1889⟩,⟨Z2871,(R (R Z7033 u64 64) u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z232 65),Z4220,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,(R Z5016 u112 112),Z1293,Z1293⟩,⟨(R u43 Z2224 43),(R Z5744 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3077 u64 64),(R Z7425 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4453 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1471,(R (R Z5298 u106 106) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2530 49),Z6740,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,Z7571,Z3351,Z3351⟩⟩,⟨⟨Z962,(R (R Z4769 u8 8) u22 22),Z962,Z962⟩,⟨Z1660,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1660,Z1660⟩,⟨(R u113 Z2708 113),Z6874,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3598,Z7741,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3868,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R (R Z4892 u8 8) u106 106) u126 126),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z1969 u46 46),(R (R (R (R Z5627 u26 26) u90 90) u102 102) u112 112),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2887,(R Z7098 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R Z324 u8 8),(R Z4308 u126 126),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1385,(R Z5194 u87 87),Z1385,Z1385⟩,⟨(R u43 Z2249 43),(R (R Z5781 u112 112) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3101,(R Z7457 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u45 Z631 45),(R Z4492 u106 106),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1572,(R (R Z5340 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u49 Z2579 49),(R Z6792 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3415,(R Z7622 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z996,(R Z4789 u8 8),Z996,Z996⟩,⟨Z1754,(R Z5532 u87 87),Z1754,Z1754⟩,⟨(R Z2782 u126 126),(R Z6939 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3637,(R Z7769 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,(R Z3976 u8 8),Z141,Z141⟩,⟨Z1164,(R Z4938 u87 87),Z1164,Z1164⟩,⟨Z2049,(R (R (R Z5643 u26 26) u90 90) u112 112),Z2049,Z2049⟩,⟨Z2960,Z7158,Z2960,Z2960⟩⟩,⟨⟨(R u80 Z388 80),(R Z4383 u87 87),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1411,(R Z5234 u87 87),Z1411,Z1411⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z5843 u112 112),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R Z3235 u64 64),Z7483,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4592 u102 102),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1588,(R Z5380 u126 126),Z1588,Z1588⟩,⟨Z2639,Z6824,Z2639,Z2639⟩,⟨Z3493,(R (R Z7659 u64 64) u94 94),Z3493,Z3493⟩⟩,⟨⟨Z1018,(R (R (R Z4821 u8 8) u87 87) u112 112),Z1018,Z1018⟩,⟨(R u107 Z1827 107),(R (R (R Z5561 u87 87) u102 102) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2810,(R Z6977 u70 70),Z2810,Z2810⟩,⟨Z3716,(R Z7791 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,Z7827,(R u1 Z18 1)⟩,⟨Z1038,(R (R Z4843 u8 8) u106 106),Z1038,Z1038⟩,⟨Z1876,(R (R Z5598 u26 26) u90 90),Z1876,Z1876⟩,⟨Z2852,(R Z7018 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z187,(R Z4116 u126 126),Z187,Z187⟩,⟨Z1243,(R (R (R Z4986 u26 26) u90 90) u112 112),Z1243,Z1243⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5683 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3031 107),(R (R Z7289 u64 64) u74 74),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4430 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1449,(R Z5269 u102 102),Z1449,Z1449⟩,⟨(R u113 Z2516 113),(R Z6723 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,Z7546,Z3317,Z3317⟩⟩,⟨⟨Z928,(R Z4732 u126 126),Z928,Z928⟩,⟨Z1627,(R (R (R (R Z5441 u22 22) u26 26) u90 90) u126 126),Z1627,Z1627⟩,⟨Z2673,Z6856,Z2673,Z2673⟩,⟨Z3555,(R Z7701 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1090 u87 87),(R Z4872 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u45 Z1910 45),(R (R Z5614 u26 26) u90 90),(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2875,Z7068,Z2875,Z2875⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4240,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R Z1302 u90 90),(R Z5021 u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2230 107),(R Z5761 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3083,Z7429,Z3083,Z3083⟩⟩,⟨⟨Z565,(R (R Z4460 u26 26) u90 90),Z565,Z565⟩,⟨Z1489,(R Z5306 u112 112),Z1489,Z1489⟩,⟨(R u113 Z2550 113),(R Z6747 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,(R Z7587 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z983 u87 87),(R Z4773 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u80 Z1670 80),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨Z2734,(R Z6880 u64 64),Z2734,Z2734⟩,⟨Z3603,Z7748,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1152,(R (R Z4897 u8 8) u112 112),Z1152,Z1152⟩,⟨Z2018,(R (R (R Z5631 u26 26) u90 90) u102 102),Z2018,Z2018⟩,⟨Z2892,Z7113,Z2892,Z2892⟩⟩,⟨⟨Z333,(R (R (R Z4319 u22 22) u26 26) u90 90),Z333,Z333⟩,⟨Z1391,Z5201,Z1391,Z1391⟩,⟨(R u107 Z2276 107),(R Z5792 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3108 45),Z7464,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z724,(R Z4524 u102 102),Z724,Z724⟩,⟨Z1576,(R (R Z5345 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3433,(R Z7632 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z1000,(R (R Z4794 u8 8) u112 112),Z1000,Z1000⟩,⟨(R (R Z1779 u102 102) u106 106),(R (R Z5543 u87 87) u102 102),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2787,(R Z6943 u70 70),Z2787,Z2787⟩,⟨Z3654,(R (R Z7775 u64 64) u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4000 u8 8) u26 26) u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1168,(R (R Z4952 u22 22) u87 87),Z1168,Z1168⟩,⟨Z2054,(R (R Z5647 u26 26) u90 90),Z2054,Z2054⟩,⟨(R (R Z2993 u106 106) u126 126),(R Z7162 u64 64),(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨Z398,(R (R Z4400 u87 87) u106 106),Z398,Z398⟩,⟨Z1419,(R (R Z5238 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u49 Z2490 49),(R (R (R Z5855 u106 106) u112 112) u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3244,(R Z7488 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4616 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1592,(R Z5401 u126 126),Z1592,Z1592⟩,⟨Z2647,Z6833,Z2647,Z2647⟩,⟨Z3500,Z7667,Z3500,Z3500⟩⟩,⟨⟨Z1022,(R (R Z4825 u8 8) u87 87),Z1022,Z1022⟩,⟨Z1843,(R (R (R Z5575 u87 87) u106 106) u126 126),Z1843,Z1843⟩,⟨Z2819,(R Z6994 u70 70),Z2819,Z2819⟩,⟨Z3735,Z7797,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,Z7833,(R u65 Z23 65)⟩,⟨Z1042,(R Z4849 u8 8),Z1042,Z1042⟩,⟨Z1880,(R (R (R Z5602 u26 26) u90 90) u106 106),Z1880,Z1880⟩,⟨(R Z2861 u64 64),(R Z7022 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z192,(R (R Z4201 u26 26) u90 90),Z192,Z192⟩,⟨(R Z1252 u87 87),(R (R Z4990 u26 26) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R Z2178 u46 46),(R Z5711 u106 106),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u107 Z3042 107),Z7401,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4440 u26 26) u90 90) u102 102),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1459,Z5274,Z1459,Z1459⟩,⟨Z2522,(R Z6727 u70 70),Z2522,Z2522⟩,⟨Z3321,Z7553,Z3321,Z3321⟩⟩,⟨⟨(R Z933 u90 90),(R Z4739 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5473 u22 22) u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2677,Z6864,Z2677,Z2677⟩,⟨Z3575,Z7723,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1122,(R (R Z4876 u8 8) u102 102),Z1122,Z1122⟩,⟨Z1955,(R (R Z5618 u26 26) u90 90),Z1955,Z1955⟩,⟨Z2879,Z7075,Z2879,Z2879⟩⟩,⟨⟨Z314,Z4252,Z314,Z314⟩,⟨Z1360,(R Z5037 u112 112),Z1360,Z1360⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z5769 u112 112),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3093,(R Z7444 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4464 u26 26) u90 90) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1515 u77 77) u94 94) u125 125),(R Z5328 u87 87),(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R (R Z1515 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2554 113),Z6783,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3376,(R (R Z7604 u64 64) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R Z988 u87 87),(R Z4777 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5518 u26 26) u87 87) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2751,(R Z6887 u70 70),Z2751,Z2751⟩,⟨Z3615,Z7757,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1156,(R Z4902 u8 8),Z1156,Z1156⟩,⟨Z2029,(R (R Z5635 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u113 Z2928 113),(R Z7141 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4369 u26 26) u87 87) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1397,(R (R Z5214 u22 22) u102 102),Z1397,Z1397⟩,⟨(R u45 Z2309 45),(R Z5807 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3121 45),Z7471,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4568 u106 106),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1580,(R (R Z5349 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u113 Z2613 113),Z6811,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,Z7650,Z3460,Z3460⟩⟩,⟨⟨Z1004,(R Z4798 u8 8),Z1004,Z1004⟩,⟨Z1784,(R Z5547 u87 87),Z1784,Z1784⟩,⟨Z2795,(R Z6952 u70 70),Z2795,Z2795⟩,⟨Z3680,(R (R Z7781 u64 64) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4048 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1206,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1206,Z1206⟩,⟨Z2061,(R (R Z5651 u26 26) u90 90),Z2061,Z2061⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),Z7167,(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4414 u87 87) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1430,(R (R (R Z5242 u26 26) u90 90) u112 112),Z1430,Z1430⟩,⟨(R u49 Z2499 49),(R Z5865 u112 112),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7508,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4632 u102 102) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,(R (R (R (R Z5418 u22 22) u26 26) u87 87) u90 90),Z1605,Z1605⟩,⟨Z2652,Z6842,Z2652,Z2652⟩,⟨Z3519,(R Z7672 u64 64),Z3519,Z3519⟩⟩,⟨⟨Z1026,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1026,Z1026⟩,⟨Z1850,(R (R Z5580 u87 87) u112 112),Z1850,Z1850⟩,⟨(R Z2835 u87 87),(R (R Z7000 u64 64) u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨Z3759,Z7806,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R Z7842 u64 64),(R u65 Z27 65)⟩,⟨(R Z1065 u22 22),(R Z4859 u8 8),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1885,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1885,Z1885⟩,⟨Z2867,(R (R Z7026 u64 64) u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z199 1),Z4206,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1278 u26 26),(R Z5007 u112 112),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2218 43),(R (R Z5727 u102 102) u112 112),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3052,Z7406,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4449 u26 26) u90 90) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1465 u90 90),Z5281,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u49 Z2526 49),Z6734,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3326,(R Z7563 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z957,(R Z4747 u8 8),Z957,Z957⟩,⟨Z1656,(R (R Z5484 u22 22) u102 102),Z1656,Z1656⟩,⟨(R u49 Z2682 49),Z6870,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3582,(R Z7735 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R (R Z4881 u8 8) u102 102) u126 126),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1964 u46 46),(R (R (R Z5623 u26 26) u90 90) u126 126),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2883,(R Z7081 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z320,(R Z4293 u112 112),Z320,Z320⟩,⟨Z1381,(R Z5048 u112 112),Z1381,Z1381⟩,⟨(R u43 Z2245 43),(R (R Z5774 u106 106) u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3097,Z7451,Z3097,Z3097⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4468 u26 26) u90 90),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5334 u87 87) u106 106),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2558 113),Z6787,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3384,Z7613,Z3384,Z3384⟩⟩,⟨⟨Z992,(R Z4783 u8 8),Z992,Z992⟩,⟨Z1731,(R (R Z5524 u87 87) u102 102),Z1731,Z1731⟩,⟨(R Z2759 u22 22),(R Z6898 u70 70),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3620,(R Z7762 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,Z4927,Z1160,Z1160⟩,⟨(R (R Z2044 u101 101) u111 111),(R (R (R Z5639 u26 26) u90 90) u106 106),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z2947,Z7152,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z384 80),(R Z4376 u87 87),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1403,(R Z5224 u87 87),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5828 u102 102) u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7476,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4579,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1584,(R Z5368 u112 112),Z1584,Z1584⟩,⟨Z2626,(R Z6820 u94 94),Z2626,Z2626⟩,⟨Z3467,(R Z7654 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z1008,(R (R (R (R Z4813 u8 8) u26 26) u87 87) u90 90),Z1008,Z1008⟩,⟨Z1807,(R (R Z5551 u87 87) u102 102),Z1807,Z1807⟩,⟨Z2802,(R (R Z6973 u70 70) u94 94),Z2802,Z2802⟩,⟨Z3690,(R (R Z7786 u64 64) u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4072 u26 26) u90 90),Z175,Z175⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4977 u87 87) u126 126),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2081,Z5665,Z2081,Z2081⟩,⟨(R u43 Z3005 43),(R Z7198 u74 74),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4422 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1434 u26 26),(R (R Z5246 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u113 Z2507 113),Z6007,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3295,Z7526,Z3295,Z3295⟩⟩,⟨⟨Z883,(R (R Z4676 u106 106) u112 112),Z883,Z883⟩,⟨Z1617,(R (R (R Z5433 u22 22) u26 26) u90 90),Z1617,Z1617⟩,⟨Z2662,Z6846,Z2662,Z2662⟩,⟨Z3536,(R Z7677 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z1030,(R (R (R (R Z4833 u8 8) u26 26) u90 90) u112 112),Z1030,Z1030⟩,⟨Z1859,(R (R (R Z5590 u26 26) u90 90) u102 102),Z1859,Z1859⟩,⟨(R Z2839 u87 87),(R (R Z7004 u70 70) u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z3763,(R Z7817 u64 64),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R Z7822 u64 64),(R u1 Z4 1)⟩,⟨Z1035,(R Z4840 u8 8),Z1035,Z1035⟩,⟨Z1869,(R (R Z5595 u26 26) u90 90),Z1869,Z1869⟩,⟨Z2846,(R Z7010 u70 70),Z2846,Z2846⟩⟩,⟨⟨Z184,(R Z4100 u106 106),Z184,Z184⟩,⟨Z1240,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1240,Z1240⟩,⟨(R (R Z2097 u102 102) u112 112),(R Z5675 u112 112),(R (R Z2097 u102 102) u112 112),(R (R Z2097 u102 102) u112 112)⟩,⟨(R u43 Z3016 43),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4427 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1446,Z5258,Z1446,Z1446⟩,⟨(R u113 Z2513 113),(R Z6719 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3314 u112 112) u126 126),(R (R Z7538 u64 64) u94 94),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4708 u112 112),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1624 u87 87),(R (R (R (R Z5438 u22 22) u26 26) u90 90) u112 112),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2670,(R Z6851 u94 94),Z2670,Z2670⟩,⟨Z3550,(R Z7684 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R Z7851 u64 64),(R u65 Z34 65)⟩,⟨Z1078,(R (R Z4868 u8 8) u102 102),Z1078,Z1078⟩,⟨(R u45 Z1892 45),(R (R (R Z5611 u26 26) u90 90) u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2872,(R (R Z7035 u64 64) u70 70),Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z4224 u102 102),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1296,Z5018,Z1296,Z1296⟩,⟨(R u43 Z2225 43),(R (R Z5745 u112 112) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3078 u64 64),Z7426,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4455 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1472,(R Z5303 u112 112),Z1472,Z1472⟩,⟨(R u49 Z2531 49),Z6742,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,Z7573,Z3352,Z3352⟩⟩,⟨⟨Z970,(R (R Z4770 u8 8) u87 87),Z970,Z970⟩,⟨(R u80 Z1661 80),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2714 113),Z6875,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3599,Z7743,Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1149,(R (R Z4894 u8 8) u112 112),Z1149,Z1149⟩,⟨Z1996,(R (R (R Z5628 u26 26) u90 90) u102 102),Z1996,Z1996⟩,⟨Z2888,(R Z7109 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4315 u22 22) u87 87),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1387,(R (R Z5195 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u43 Z2250 43),(R Z5782 u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3102,(R (R Z7460 u64 64) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u45 Z633 45),(R Z4496 u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1573,(R (R Z5341 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u49 Z2588 49),Z6794,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3417,(R Z7626 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z997,(R Z4790 u8 8),Z997,Z997⟩,⟨Z1755,(R (R Z5536 u87 87) u106 106),Z1755,Z1755⟩,⟨(R Z2783 u102 102),(R Z6940 u70 70),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3639,(R Z7770 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z150,(R (R (R Z3997 u8 8) u26 26) u90 90),Z150,Z150⟩,⟨Z1165,(R (R Z4939 u26 26) u90 90),Z1165,Z1165⟩,⟨Z2050,(R (R (R Z5644 u26 26) u90 90) u112 112),Z2050,Z2050⟩,⟨Z2963,Z7159,Z2963,Z2963⟩⟩,⟨⟨Z389,(R Z4384 u87 87),Z389,Z389⟩,⟨Z1412,(R (R Z5235 u26 26) u90 90),Z1412,Z1412⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z5845 u112 112) u126 126),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R Z3236 u64 64),Z7484,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4596,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1589,(R Z5382 u102 102),Z1589,Z1589⟩,⟨Z2640,Z6825,Z2640,Z2640⟩,⟨Z3495,Z7660,Z3495,Z3495⟩⟩,⟨⟨Z1019,(R (R Z4822 u8 8) u87 87),Z1019,Z1019⟩,⟨(R u107 Z1828 107),(R (R Z5562 u87 87) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2815,(R Z6978 u70 70),Z2815,Z2815⟩,⟨Z3719,(R Z7792 u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R Z7829 u64 64),(R u65 Z19 65)⟩,⟨Z1039,(R Z4846 u8 8),Z1039,Z1039⟩,⟨Z1877,(R (R Z5599 u26 26) u90 90),Z1877,Z1877⟩,⟨Z2853,(R Z7019 u70 70),Z2853,Z2853⟩⟩,⟨⟨Z188,Z4120,Z188,Z188⟩,⟨Z1245,(R (R Z4987 u26 26) u90 90),Z1245,Z1245⟩,⟨Z2175,(R Z5691 u126 126),Z2175,Z2175⟩,⟨(R u107 Z3035 107),(R (R Z7291 u64 64) u74 74),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z512,(R (R Z4431 u26 26) u90 90),Z512,Z512⟩,⟨Z1456,Z5270,Z1456,Z1456⟩,⟨(R u113 Z2518 113),(R Z6724 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3318,Z7548,Z3318,Z3318⟩⟩,⟨⟨(R Z930 u90 90),(R Z4734 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1630,(R (R (R Z5442 u22 22) u26 26) u90 90),Z1630,Z1630⟩,⟨Z2674,Z6857,Z2674,Z2674⟩,⟨Z3557,(R (R Z7704 u64 64) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1091 u87 87),(R Z4873 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1944,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1944,Z1944⟩,⟨Z2876,Z7069,Z2876,Z2876⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4244,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1304 u90 90),(R Z5024 u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2238 107),(R (R Z5763 u102 102) u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3087,Z7432,Z3087,Z3087⟩⟩,⟨⟨Z579,(R (R (R Z4461 u26 26) u90 90) u126 126),Z579,Z579⟩,⟨Z1490,(R (R (R Z5314 u22 22) u26 26) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2551 113),(R Z6758 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3372,(R Z7599 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z984 u87 87),(R Z4774 u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u80 Z1671 80),(R (R (R (R Z5515 u26 26) u87 87) u90 90) u106 106),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨Z2742,(R Z6882 u64 64),Z2742,Z2742⟩,⟨Z3606,Z7750,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1153,(R Z4898 u8 8),Z1153,Z1153⟩,⟨Z2020,(R (R (R Z5632 u26 26) u90 90) u106 106),Z2020,Z2020⟩,⟨Z2893,Z7114,Z2893,Z2893⟩⟩,⟨⟨Z335,(R (R Z4337 u22 22) u102 102),Z335,Z335⟩,⟨Z1393,(R Z5203 u112 112),Z1393,Z1393⟩,⟨(R u107 Z2277 107),(R Z5793 u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3111 45),(R Z7467 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4540,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1577,(R (R (R Z5346 u26 26) u90 90) u106 106),Z1577,Z1577⟩,⟨(R u113 Z2604 113),(R Z6805 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3434,(R Z7642 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z1001,(R Z4795 u8 8),Z1001,Z1001⟩,⟨(R Z1780 u102 102),(R Z5544 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2790,(R Z6947 u70 70),Z2790,Z2790⟩,⟨Z3656,(R Z7776 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4032 u8 8) u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1170,(R (R (R Z4953 u22 22) u26 26) u90 90),Z1170,Z1170⟩,⟨Z2055,(R (R (R Z5648 u26 26) u90 90) u126 126),Z2055,Z2055⟩,⟨(R (R Z2994 u90 90) u126 126),Z7163,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4404 u87 87) u112 112),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1420,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1420,Z1420⟩,⟨(R u49 Z2491 49),(R (R Z5856 u106 106) u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3246,Z7502,Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4620,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1594,(R (R Z5403 u106 106) u112 112),Z1594,Z1594⟩,⟨Z2649,(R Z6839 u94 94),Z2649,Z2649⟩,⟨Z3501,Z7668,Z3501,Z3501⟩⟩,⟨⟨Z1023,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1023,Z1023⟩,⟨Z1844,(R (R Z5577 u87 87) u112 112),Z1844,Z1844⟩,⟨Z2821,(R Z6995 u70 70),Z2821,Z2821⟩,⟨Z3741,Z7798,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R Z7836 u64 64),(R u65 Z24 65)⟩,⟨Z1062,(R (R Z4854 u8 8) u112 112),Z1062,Z1062⟩,⟨Z1881,(R (R (R Z5603 u26 26) u90 90) u112 112),Z1881,Z1881⟩,⟨(R Z2864 u64 64),(R Z7023 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z193,(R (R Z4202 u26 26) u90 90),Z193,Z193⟩,⟨Z1254,(R Z4994 u102 102),Z1254,Z1254⟩,⟨(R u43 Z2212 43),(R Z5712 u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3044 107),(R Z7402 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4441 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1460 u90 90),(R Z5275 u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u49 Z2523 49),(R Z6728 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3322,(R Z7556 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R Z934 u90 90),(R Z4740 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5477 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2679,Z6865,Z2679,Z2679⟩,⟨Z3578,(R Z7726 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,(R (R (R Z4878 u8 8) u102 102) u112 112),Z1125,Z1125⟩,⟨Z1956,(R (R (R Z5620 u26 26) u90 90) u112 112),Z1956,Z1956⟩,⟨Z2880,Z7076,Z2880,Z2880⟩⟩,⟨⟨Z315,(R Z4259 u87 87),Z315,Z315⟩,⟨Z1362,(R Z5040 u126 126),Z1362,Z1362⟩,⟨Z2242,Z5770,Z2242,Z2242⟩,⟨Z3094,Z7447,Z3094,Z3094⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4465 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),(R Z5330 u87 87),(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2555 113),(R Z6784 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3378,Z7608,Z3378,Z3378⟩⟩,⟨⟨Z989,(R (R Z4779 u8 8) u112 112),Z989,Z989⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2755,(R Z6889 u70 70),Z2755,Z2755⟩,⟨Z3616,(R Z7758 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1157,(R (R Z4903 u8 8) u126 126),Z1157,Z1157⟩,⟨Z2032,(R (R (R Z5636 u26 26) u90 90) u126 126),Z2032,Z2032⟩,⟨(R u113 Z2934 113),(R Z7142 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4370 u26 26) u87 87) u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1398,(R (R Z5217 u22 22) u112 112),Z1398,Z1398⟩,⟨(R u45 Z2310 45),(R (R Z5809 u112 112) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3176,(R Z7473 u64 64),Z3176,Z3176⟩⟩,⟨⟨Z750,(R Z4572 u112 112),Z750,Z750⟩,⟨Z1581,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1581,Z1581⟩,⟨(R u113 Z2614 113),Z6812,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R Z7651 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z1005,(R (R (R (R Z4800 u8 8) u22 22) u26 26) u90 90),Z1005,Z1005⟩,⟨(R u43 Z1789 43),(R Z5548 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2796,(R Z6953 u70 70),Z2796,Z2796⟩,⟨Z3684,(R Z7782 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,⟨Z1208,(R Z4969 u87 87),Z1208,Z1208⟩,⟨Z2063,(R (R (R Z5652 u26 26) u90 90) u126 126),Z2063,Z2063⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),(R Z7169 u64 64),(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4416 u87 87) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1431,(R (R Z5243 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u49 Z2503 49),(R (R Z5866 u112 112) u126 126),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7511 u64 64),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4636 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,(R (R (R Z5423 u22 22) u87 87) u102 102),Z1610,Z1610⟩,⟨Z2653,Z6843,Z2653,Z2653⟩,⟨Z3521,Z7673,Z3521,Z3521⟩⟩,⟨⟨Z1027,(R (R (R (R Z4830 u8 8) u26 26) u90 90) u102 102),Z1027,Z1027⟩,⟨Z1853,(R (R Z5587 u26 26) u90 90),Z1853,Z1853⟩,⟨(R Z2836 u87 87),(R (R Z7001 u70 70) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z3760,(R Z7811 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R Z7845 u64 64),(R u65 Z28 65)⟩,⟨(R Z1067 u22 22),(R (R Z4860 u8 8) u102 102),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1886,(R (R Z5607 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2868,(R Z7027 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z200 1),Z4208,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1279 u26 26),(R Z5010 u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2221 43),(R Z5733 u112 112),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3067,Z7407,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4450 u26 26) u90 90) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,(R (R Z5287 u102 102) u112 112),Z1466,Z1466⟩,⟨(R u49 Z2527 49),Z6736,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3328,(R Z7565 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z958,(R Z4748 u8 8),Z958,Z958⟩,⟨(R u80 Z1657 80),(R (R Z5487 u22 22) u102 102),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2687 49),Z6871,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3589,(R Z7736 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1143 u94 94),(R (R Z4884 u8 8) u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1965 u46 46),(R (R Z5624 u26 26) u90 90),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2884,Z7089,Z2884,Z2884⟩⟩,⟨⟨(R Z321 u8 8),(R Z4294 u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1382,(R (R Z5049 u112 112) u126 126),Z1382,Z1382⟩,⟨(R u43 Z2246 43),(R (R Z5777 u106 106) u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3098,(R Z7452 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u80 Z609 80),Z4476,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1543 u14 14) u22 22),(R (R Z5335 u87 87) u112 112),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨Z2574,Z6788,Z2574,Z2574⟩,⟨Z3385,Z7615,Z3385,Z3385⟩⟩,⟨⟨Z993,(R (R Z4785 u8 8) u87 87),Z993,Z993⟩,⟨Z1742,(R (R Z5526 u87 87) u106 106),Z1742,Z1742⟩,⟨Z2764,(R (R Z6910 u70 70) u74 74),Z2764,Z2764⟩,⟨Z3632,(R Z7765 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,(R Z4929 u102 102),Z1161,Z1161⟩,⟨(R (R Z2046 u101 101) u111 111),(R (R (R Z5640 u26 26) u90 90) u106 106),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z2949,Z7154,Z2949,Z2949⟩⟩,⟨⟨Z385,(R Z4379 u87 87),Z385,Z385⟩,⟨Z1408,(R Z5225 u87 87),Z1408,Z1408⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5829 u102 102) u112 112),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,(R Z7478 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4584 u126 126),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1585,(R Z5374 u102 102),Z1585,Z1585⟩,⟨Z2628,Z6821,Z2628,Z2628⟩,⟨Z3488,(R Z7655 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1009,(R (R Z4814 u8 8) u87 87),Z1009,Z1009⟩,⟨(R u107 Z1815 107),(R (R Z5554 u87 87) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2807,(R Z6974 u70 70),Z2807,Z2807⟩,⟨Z3707,(R Z7787 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z178,Z4076,Z178,Z178⟩,⟨(R Z1223 u22 22),(R (R Z4979 u26 26) u90 90),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2082,(R Z5667 u112 112),Z2082,Z2082⟩,⟨(R u43 Z3007 43),(R (R Z7226 u64 64) u74 74),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4423 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1435 u26 26),Z5247,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2508 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3297,Z7529,Z3297,Z3297⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4680 u106 106),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z1619 u87 87),(R (R (R Z5434 u22 22) u26 26) u90 90),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2663,(R Z6847 u64 64),Z2663,Z2663⟩,⟨Z3543,Z7678,Z3543,Z3543⟩⟩,⟨⟨Z1031,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1031,Z1031⟩,⟨Z1860,(R (R Z5591 u26 26) u90 90),Z1860,Z1860⟩,⟨Z2840,(R (R Z7005 u70 70) u94 94),Z2840,Z2840⟩,⟨Z3764,Z7818,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,Z7823,(R u1 Z8 1)⟩,⟨Z1036,(R (R Z4841 u8 8) u102 102),Z1036,Z1036⟩,⟨Z1870,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1870,Z1870⟩,⟨Z2847,(R (R Z7015 u64 64) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z185,(R Z4104 u112 112),Z185,Z185⟩,⟨Z1241,(R (R Z4984 u26 26) u90 90),Z1241,Z1241⟩,⟨(R (R Z2099 u102 102) u112 112),(R Z5680 u102 102),(R (R Z2099 u102 102) u112 112),(R (R Z2099 u102 102) u112 112)⟩,⟨(R u43 Z3018 43),(R (R Z7282 u64 64) u74 74),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4428 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1447,(R Z5262 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2514 113),(R Z6721 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3315 u112 112),Z7539,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z921,(R Z4716 u126 126),Z921,Z921⟩,⟨Z1625,(R (R (R Z5439 u22 22) u26 26) u90 90),Z1625,Z1625⟩,⟨Z2671,(R Z6852 u94 94),Z2671,Z2671⟩,⟨Z3551,(R Z7686 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R Z7852 u64 64),Z35⟩,⟨Z1088,(R Z4869 u8 8),Z1088,Z1088⟩,⟨(R u45 Z1899 45),(R (R (R Z5612 u26 26) u90 90) u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2873,(R (R Z7036 u64 64) u70 70),Z2873,Z2873⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4232 u106 106),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1299,(R Z5019 u126 126),Z1299,Z1299⟩,⟨(R u107 Z2228 107),(R Z5746 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3080,Z7427,Z3080,Z3080⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4456 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1473,(R Z5304 u112 112),Z1473,Z1473⟩,⟨(R u49 Z2532 49),Z6744,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3353,(R Z7577 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z971,(R (R (R Z4771 u8 8) u26 26) u90 90),Z971,Z971⟩,⟨(R u80 Z1668 80),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2720 113),(R Z6877 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3601,Z7744,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1150,(R (R Z4895 u8 8) u112 112),Z1150,Z1150⟩,⟨Z2006,(R (R (R Z5629 u26 26) u90 90) u102 102),Z2006,Z2006⟩,⟨Z2889,Z7111,Z2889,Z2889⟩⟩,⟨⟨Z326,(R (R (R Z4317 u22 22) u26 26) u90 90),Z326,Z326⟩,⟨Z1388,Z5196,Z1388,Z1388⟩,⟨(R u43 Z2251 43),(R Z5786 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3103,Z7461,Z3103,Z3103⟩⟩,⟨⟨(R u45 Z634 45),(R Z4508 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1574,(R (R Z5342 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u49 Z2591 49),Z6796,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3418,(R Z7629 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z998,(R (R Z4791 u8 8) u102 102),Z998,Z998⟩,⟨Z1756,(R (R Z5537 u87 87) u112 112),Z1756,Z1756⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6941 u70 70),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,⟨Z3641,(R Z7771 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z3998 u8 8) u26 26) u90 90),Z156,Z156⟩,⟨Z1166,(R Z4947 u112 112),Z1166,Z1166⟩,⟨Z2051,(R (R (R (R Z5645 u26 26) u90 90) u112 112) u126 126),Z2051,Z2051⟩,⟨(R Z2970 u26 26),Z7160,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4388 u87 87),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1413,(R (R Z5236 u26 26) u90 90),Z1413,Z1413⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z5846 u112 112),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3237,(R Z7485 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z820 80),(R Z4600 u106 106),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1590,Z5386,Z1590,Z1590⟩,⟨Z2645,Z6826,Z2645,Z2645⟩,⟨Z3496,Z7662,Z3496,Z3496⟩⟩,⟨⟨Z1020,(R (R Z4823 u8 8) u87 87),Z1020,Z1020⟩,⟨Z1837,(R (R Z5567 u87 87) u112 112),Z1837,Z1837⟩,⟨Z2816,(R Z6979 u70 70),Z2816,Z2816⟩,⟨Z3722,(R (R Z7793 u64 64) u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R Z7831 u64 64),(R u65 Z20 65)⟩,⟨Z1040,(R (R Z4847 u8 8) u126 126),Z1040,Z1040⟩,⟨Z1878,(R (R (R Z5600 u26 26) u90 90) u102 102),Z1878,Z1878⟩,⟨Z2856,(R Z7020 u70 70),Z2856,Z2856⟩⟩,⟨⟨Z190,Z4192,Z190,Z190⟩,⟨Z1246,(R (R Z4988 u26 26) u90 90),Z1246,Z1246⟩,⟨(R Z2176 u46 46),(R (R Z5693 u106 106) u112 112),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u107 Z3037 107),Z7398,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4432 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1457,(R Z5271 u106 106),Z1457,Z1457⟩,⟨(R u113 Z2520 113),(R Z6725 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3319,(R Z7551 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4737 u8 8) u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1636,(R (R Z5446 u22 22) u102 102),Z1636,Z1636⟩,⟨Z2675,Z6858,Z2675,Z2675⟩,⟨Z3560,Z7708,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3845,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,(R (R Z4874 u8 8) u126 126),Z1093,Z1093⟩,⟨Z1950,(R (R Z5616 u26 26) u90 90),Z1950,Z1950⟩,⟨Z2877,Z7070,Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R Z4246 u126 126),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R Z1305 u90 90),(R (R Z5031 u102 102) u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2239 107),(R Z5764 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3089,(R Z7433 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z581,(R (R (R Z4462 u26 26) u90 90) u126 126),Z581,Z581⟩,⟨Z1503,(R (R Z5319 u22 22) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2552 113),Z6779,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3373,(R Z7601 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R Z985 u87 87),(R Z4775 u8 8),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1673 u94 94),(R (R (R (R Z5516 u26 26) u87 87) u90 90) u112 112),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2745,(R Z6883 u64 64),Z2745,Z2745⟩,⟨Z3613,(R Z7753 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,(R (R Z4899 u8 8) u126 126),Z1154,Z1154⟩,⟨Z2021,(R (R (R Z5633 u26 26) u90 90) u112 112),Z2021,Z2021⟩,⟨(R u49 Z2898 49),(R Z7138 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z344,(R (R Z4338 u22 22) u102 102),Z344,Z344⟩,⟨Z1394,Z5207,Z1394,Z1394⟩,⟨(R u107 Z2278 107),(R Z5795 u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3113 45),Z7468,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4556,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,(R (R (R Z5347 u26 26) u90 90) u112 112),Z1578,Z1578⟩,⟨(R u113 Z2605 113),Z6806,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3439,Z7644,Z3439,Z3439⟩⟩,⟨⟨Z1002,(R Z4796 u8 8),Z1002,Z1002⟩,⟨(R Z1781 u106 106),(R (R Z5545 u87 87) u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2791,(R (R Z6950 u70 70) u94 94),Z2791,Z2791⟩,⟨Z3671,(R Z7777 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4036 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1172,(R Z4959 u22 22),Z1172,Z1172⟩,⟨Z2057,(R (R Z5649 u26 26) u90 90),Z2057,Z2057⟩,⟨(R (R (R Z2995 u90 90) u106 106) u126 126),Z7164,(R (R (R Z2995 u90 90) u106 106) u126 126),(R (R (R Z2995 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4408 u87 87),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1421,(R (R Z5240 u26 26) u90 90),Z1421,Z1421⟩,⟨(R u49 Z2492 49),(R Z5863 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3255,Z7505,Z3255,Z3255⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4624 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1599,(R Z5408 u112 112),Z1599,Z1599⟩,⟨Z2650,Z6840,Z2650,Z2650⟩,⟨Z3505,Z7669,Z3505,Z3505⟩⟩,⟨⟨Z1024,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1024,Z1024⟩,⟨Z1847,(R (R Z5578 u87 87) u112 112),Z1847,Z1847⟩,⟨Z2827,(R Z6997 u70 70),Z2827,Z2827⟩,⟨Z3756,Z7803,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R Z7839 u64 64),(R u65 Z25 65)⟩,⟨(R Z1063 u22 22),(R Z4855 u8 8),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1882,(R (R Z5604 u26 26) u90 90),Z1882,Z1882⟩,⟨(R Z2865 u64 64),(R Z7024 u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z194,(R (R Z4203 u26 26) u90 90),Z194,Z194⟩,⟨(R Z1275 u26 26),(R Z4997 u112 112),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2213 43),(R Z5720 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),Z7404,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4443 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1462 u90 90),(R Z5277 u102 102),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u49 Z2524 49),(R (R Z6730 u64 64) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7560 u64 64),Z3324,Z3324⟩⟩,⟨⟨Z936,(R (R Z4743 u8 8) u102 102),Z936,Z936⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5481 u22 22) u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2680,(R Z6868 u64 64),Z2680,Z2680⟩,⟨Z3579,(R Z7729 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,(R (R Z4879 u8 8) u102 102),Z1128,Z1128⟩,⟨Z1959,(R (R Z5621 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2881,Z7078,Z2881,Z2881⟩⟩,⟨⟨Z317,(R (R Z4262 u26 26) u90 90),Z317,Z317⟩,⟨Z1365,(R (R Z5042 u106 106) u112 112),Z1365,Z1365⟩,⟨(R u43 Z2243 43),(R Z5772 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3095,Z7448,Z3095,Z3095⟩⟩,⟨⟨(R u80 Z597 80),(R (R Z4466 u26 26) u90 90),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R (R Z1517 u77 77) u94 94) u125 125),(R Z5331 u87 87),(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R (R Z1517 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2556 113),Z6785,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3380,(R Z7611 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z990,(R Z4781 u8 8),Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5520 u26 26) u87 87) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2756 u22 22),(R Z6894 u70 70),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3618,Z7759,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,Z4921,Z1158,Z1158⟩,⟨Z2041,(R (R Z5637 u26 26) u90 90),Z2041,Z2041⟩,⟨(R (R Z2942 u105 105) u125 125),(R (R Z7144 u64 64) u94 94),(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4371 u26 26) u87 87) u90 90),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1399,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1399,Z1399⟩,⟨(R u45 Z2311 45),(R Z5810 u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7474,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4576,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1582,(R Z5358 u112 112),Z1582,Z1582⟩,⟨(R u113 Z2616 113),Z6813,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,(R Z7652 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z1006,(R (R Z4804 u8 8) u22 22),Z1006,Z1006⟩,⟨(R u43 Z1801 43),(R (R Z5549 u87 87) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2797,(R Z6955 u70 70),Z2797,Z2797⟩,⟨Z3686,(R Z7783 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z173,(R Z4068 u87 87),Z173,Z173⟩,⟨Z1210,(R (R Z4973 u87 87) u106 106),Z1210,Z1210⟩,⟨Z2066,Z5653,Z2066,Z2066⟩,⟨Z2999,(R Z7171 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),(R Z4420 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1432,(R (R Z5244 u26 26) u90 90),Z1432,Z1432⟩,⟨(R u49 Z2505 49),(R Z5867 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3262 u111 111),(R Z7522 u94 94),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4644 u102 102) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1611,(R (R (R Z5431 u22 22) u26 26) u90 90),Z1611,Z1611⟩,⟨Z2654,Z6844,Z2654,Z2654⟩,⟨Z3524,Z7674,Z3524,Z3524⟩⟩,⟨⟨Z1028,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1028,Z1028⟩,⟨Z1856,(R (R Z5588 u26 26) u90 90),Z1856,Z1856⟩,⟨(R Z2837 u87 87),(R (R Z7002 u70 70) u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨Z3761,Z7813,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7847 u64 64),(R u65 Z29 65)⟩,⟨Z1068,(R (R Z4863 u8 8) u112 112),Z1068,Z1068⟩,⟨Z1887,(R (R Z5608 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2869,(R (R Z7030 u64 64) u70 70),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z206 1),Z4212,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1280,(R Z5013 u102 102),Z1280,Z1280⟩,⟨(R u43 Z2222 43),(R (R Z5738 u106 106) u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3073 u64 64),(R Z7410 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4451 u26 26) u90 90) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1467,(R (R Z5290 u102 102) u126 126),Z1467,Z1467⟩,⟨(R u49 Z2528 49),Z6738,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3337,(R Z7566 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z959,(R Z4750 u8 8),Z959,Z959⟩,⟨Z1658,(R (R Z5499 u22 22) u112 112),Z1658,Z1658⟩,⟨(R u49 Z2688 49),Z6872,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3591,(R Z7737 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4885 u8 8),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1967 u46 46),(R (R (R Z5625 u26 26) u90 90) u102 102),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2885,Z7091,Z2885,Z2885⟩⟩,⟨⟨(R Z322 u8 8),(R Z4295 u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1383,(R Z5050 u112 112),Z1383,Z1383⟩,⟨(R u43 Z2247 43),(R Z5779 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3099,(R Z7455 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u80 Z610 80),Z4480,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5336 u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨Z2575,Z6789,Z2575,Z2575⟩,⟨Z3388,(R Z7617 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z994,(R (R (R Z4786 u8 8) u26 26) u90 90),Z994,Z994⟩,⟨Z1749,(R (R Z5527 u87 87) u112 112),Z1749,Z1749⟩,⟨Z2773,(R Z6932 u70 70),Z2773,Z2773⟩,⟨Z3633,(R Z7767 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3918 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1162,(R Z4932 u112 112),Z1162,Z1162⟩,⟨(R Z2047 u111 111),(R (R (R (R Z5641 u26 26) u90 90) u106 106) u126 126),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2952,Z7155,Z2952,Z2952⟩⟩,⟨⟨Z386,(R Z4380 u87 87),Z386,Z386⟩,⟨Z1409,(R (R Z5227 u87 87) u102 102),Z1409,Z1409⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z5830 u102 102) u112 112) u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3232 u64 64),Z7479,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4588,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1586,Z5375,Z1586,Z1586⟩,⟨Z2633,Z6822,Z2633,Z2633⟩,⟨Z3489,(R Z7656 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1016,(R (R Z4815 u8 8) u87 87),Z1016,Z1016⟩,⟨(R u107 Z1818 107),(R Z5556 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2808,(R Z6975 u70 70),Z2808,Z2808⟩,⟨Z3708,(R Z7788 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4980 u26 26) u90 90),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2085,Z5669,Z2085,Z2085⟩,⟨(R u43 Z3009 43),(R Z7232 u74 74),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u105 105),(R (R Z4424 u26 26) u90 90),(R (R (R Z455 u74 74) u77 77) u105 105),(R (R (R Z455 u74 74) u77 77) u105 105)⟩,⟨(R Z1437 u26 26),Z5248,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u113 Z2509 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3299,(R Z7530 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4688 u106 106) u126 126),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z1620 u87 87),(R (R (R (R Z5435 u22 22) u26 26) u90 90) u102 102),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2667,(R Z6848 u94 94),Z2667,Z2667⟩,⟨Z3545,Z7679,Z3545,Z3545⟩⟩,⟨⟨Z1032,(R (R (R Z4835 u8 8) u26 26) u90 90),Z1032,Z1032⟩,⟨Z1862,(R (R (R Z5592 u26 26) u90 90) u106 106),Z1862,Z1862⟩,⟨Z2841,(R (R Z7006 u70 70) u94 94),Z2841,Z2841⟩,⟨Z3765,Z7819,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R Z7826 u64 64),(R u1 Z12 1)⟩,⟨Z1037,(R Z4842 u8 8),Z1037,Z1037⟩,⟨Z1875,(R (R Z5597 u26 26) u90 90),Z1875,Z1875⟩,⟨Z2850,(R Z7016 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z186,Z4108,Z186,Z186⟩,⟨Z1242,(R (R (R Z4985 u26 26) u90 90) u106 106),Z1242,Z1242⟩,⟨(R (R Z2101 u102 102) u112 112),(R (R Z5682 u102 102) u112 112),(R (R Z2101 u102 102) u112 112),(R (R Z2101 u102 102) u112 112)⟩,⟨(R u43 Z3019 43),(R (R Z7286 u64 64) u74 74),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4429 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1448,(R Z5263 u112 112),Z1448,Z1448⟩,⟨(R u113 Z2515 113),(R (R Z6722 u70 70) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7545 u64 64),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨Z922,Z4720,Z922,Z922⟩,⟨Z1626,(R (R (R Z5440 u22 22) u26 26) u90 90),Z1626,Z1626⟩,⟨Z2672,(R (R Z6855 u64 64) u94 94),Z2672,Z2672⟩,⟨Z3553,(R Z7687 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1089 u87 87),(R (R Z4871 u8 8) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1905 45),(R (R Z5613 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2874,(R Z7047 u74 74),Z2874,Z2874⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4236 u112 112),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1301 u90 90),Z5020,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2229 107),(R Z5753 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3082,Z7428,Z3082,Z3082⟩⟩,⟨⟨Z559,(R (R Z4458 u26 26) u90 90),Z559,Z559⟩,⟨Z1477,(R (R Z5305 u112 112) u126 126),Z1477,Z1477⟩,⟨(R u113 Z2549 113),Z6745,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,Z7584,Z3357,Z3357⟩⟩,⟨⟨Z982,(R Z4772 u8 8),Z982,Z982⟩,⟨Z1669,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z1669,Z1669⟩,⟨(R (R Z2731 u101 101) u125 125),Z6878,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,⟨Z3602,Z7745,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1151,(R (R (R Z4896 u8 8) u112 112) u126 126),Z1151,Z1151⟩,⟨Z2017,(R (R (R (R Z5630 u26 26) u90 90) u102 102) u126 126),Z2017,Z2017⟩,⟨Z2890,Z7112,Z2890,Z2890⟩⟩,⟨⟨Z330,(R (R (R Z4318 u22 22) u26 26) u90 90),Z330,Z330⟩,⟨Z1389,Z5198,Z1389,Z1389⟩,⟨(R u43 Z2252 43),Z5787,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3104,Z7462,Z3104,Z3104⟩⟩,⟨⟨(R Z639 u14 14),Z4512,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1575,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1575,Z1575⟩,⟨(R u113 Z2602 113),(R Z6797 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3432,(R Z7631 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z999,(R Z4792 u8 8),Z999,Z999⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z5541 u87 87),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6942 u70 70),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,⟨Z3642,(R Z7772 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z3999 u8 8) u26 26) u90 90),Z161,Z161⟩,⟨Z1167,(R Z4950 u126 126),Z1167,Z1167⟩,⟨Z2052,(R (R (R Z5646 u26 26) u90 90) u112 112),Z2052,Z2052⟩,⟨(R Z2971 u26 26),Z7161,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4392 u87 87) u102 102),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1418,(R (R Z5237 u26 26) u90 90),Z1418,Z1418⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5852 u126 126),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3242,(R Z7487 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R (R u80 Z828 80) u112 112),(R Z4604 u112 112),(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨Z1591,(R (R Z5392 u102 102) u112 112),Z1591,Z1591⟩,⟨Z2646,(R Z6828 u64 64),Z2646,Z2646⟩,⟨Z3498,Z7663,Z3498,Z3498⟩⟩,⟨⟨Z1021,(R (R (R Z4824 u8 8) u87 87) u126 126),Z1021,Z1021⟩,⟨Z1841,(R (R (R Z5572 u87 87) u106 106) u112 112),Z1841,Z1841⟩,⟨Z2818,(R (R Z6981 u64 64) u70 70),Z2818,Z2818⟩,⟨Z3733,(R (R Z7795 u64 64) u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R Z7832 u64 64),(R u65 Z21 65)⟩,⟨Z1041,(R Z4848 u8 8),Z1041,Z1041⟩,⟨Z1879,(R (R Z5601 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2859,(R (R Z7021 u64 64) u70 70),Z2859,Z2859⟩⟩,⟨⟨Z191,(R Z4200 u87 87),Z191,Z191⟩,⟨(R Z1251 u87 87),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R Z2177 u46 46),(R Z5699 u112 112),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u107 Z3041 107),Z7399,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4436 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1458,(R Z5272 u112 112),Z1458,Z1458⟩,⟨(R u113 Z2521 113),(R Z6726 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3320,Z7552,Z3320,Z3320⟩⟩,⟨⟨Z932,(R (R (R Z4738 u8 8) u26 26) u90 90),Z932,Z932⟩,⟨(R Z1647 u64 64),(R (R Z5465 u22 22) u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2676,Z6863,Z2676,Z2676⟩,⟨Z3572,(R Z7711 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1094 u87 87),(R Z4875 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1953,(R (R (R Z5617 u26 26) u90 90) u102 102),Z1953,Z1953⟩,⟨Z2878,Z7074,Z2878,Z2878⟩⟩,⟨⟨Z300,(R Z4248 u126 126),Z300,Z300⟩,⟨Z1306,(R Z5033 u102 102),Z1306,Z1306⟩,⟨(R u107 Z2240 107),(R (R Z5766 u102 102) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3091,Z7440,Z3091,Z3091⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4463 u26 26) u90 90) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1514 u94 94) u125 125),(R (R (R Z5327 u26 26) u87 87) u90 90),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u113 Z2553 113),Z6781,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3375,(R Z7602 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z986,(R (R Z4776 u8 8) u102 102),Z986,Z986⟩,⟨Z1678,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1678,Z1678⟩,⟨Z2748,(R Z6886 u70 70),Z2748,Z2748⟩,⟨Z3614,Z7755,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,(R (R Z4901 u8 8) u126 126),Z1155,Z1155⟩,⟨Z2022,(R (R Z5634 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u49 Z2902 49),(R Z7140 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4355 u22 22),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1395,(R (R (R Z5209 u22 22) u26 26) u90 90),Z1395,Z1395⟩,⟨(R u45 Z2308 45),(R (R Z5802 u106 106) u112 112),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3115 45),Z7470,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4560 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1579,(R (R Z5348 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u113 Z2612 113),Z6808,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3447,Z7647,Z3447,Z3447⟩⟩,⟨⟨Z1003,(R (R Z4797 u8 8) u126 126),Z1003,Z1003⟩,⟨(R (R Z1782 u102 102) u106 106),(R (R Z5546 u87 87) u112 112),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨Z2794,(R Z6951 u70 70),Z2794,Z2794⟩,⟨Z3672,(R Z7778 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4044 u8 8) u126 126),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,(R (R Z4961 u22 22) u112 112),Z1201,Z1201⟩,⟨Z2060,(R (R (R Z5650 u26 26) u90 90) u126 126),Z2060,Z2060⟩,⟨(R (R Z2996 u90 90) u106 106),(R Z7166 u64 64),(R (R Z2996 u90 90) u106 106),(R (R Z2996 u90 90) u106 106)⟩⟩,⟨⟨Z406,(R Z4412 u87 87),Z406,Z406⟩,⟨Z1423,(R (R (R Z5241 u26 26) u90 90) u106 106),Z1423,Z1423⟩,⟨(R u49 Z2495 49),(R (R Z5864 u112 112) u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3258 u111 111) u125 125),Z7507,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4628 u102 102) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1602,(R Z5411 u112 112),Z1602,Z1602⟩,⟨Z2651,Z6841,Z2651,Z2651⟩,⟨Z3517,Z7670,Z3517,Z3517⟩⟩,⟨⟨Z1025,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1025,Z1025⟩,⟨Z1849,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1849,Z1849⟩,⟨Z2830,(R Z6999 u70 70),Z2830,Z2830⟩,⟨Z3758,Z7804,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R Z7841 u64 64),(R u65 Z26 65)⟩,⟨(R Z1064 u22 22),(R Z4858 u8 8),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1884,(R (R Z5605 u26 26) u90 90),Z1884,Z1884⟩,⟨(R Z2866 u64 64),(R Z7025 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4204 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1276 u26 26),(R Z5000 u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2214 43),Z5722,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3047,Z7405,Z3047,Z3047⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4444 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1463 u90 90),(R Z5280 u112 112),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u49 Z2525 49),Z6733,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3325,Z7561,Z3325,Z3325⟩⟩,⟨⟨Z941,(R (R Z4746 u8 8) u112 112),Z941,Z941⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5483 u22 22) u102 102) u112 112),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2681,Z6869,Z2681,Z2681⟩,⟨Z3581,(R Z7733 u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1134,(R (R Z4880 u8 8) u102 102),Z1134,Z1134⟩,⟨Z1962,(R (R Z5622 u26 26) u90 90),Z1962,Z1962⟩,⟨Z2882,Z7079,Z2882,Z2882⟩⟩,⟨⟨Z318,(R Z4284 u102 102),Z318,Z318⟩,⟨Z1371,(R Z5047 u112 112),Z1371,Z1371⟩,⟨(R u43 Z2244 43),Z5773,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3096,Z7449,Z3096,Z3096⟩⟩,⟨⟨Z599,(R (R Z4467 u26 26) u90 90),Z599,Z599⟩,⟨Z1523,(R (R Z5332 u87 87) u102 102),Z1523,Z1523⟩,⟨(R u113 Z2557 113),Z6786,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3382,Z7612,Z3382,Z3382⟩⟩,⟨⟨Z991,(R (R Z4782 u8 8) u126 126),Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5522 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2757 u22 22),(R Z6895 u70 70),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3619,Z7761,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1159,(R (R Z4924 u26 26) u90 90),Z1159,Z1159⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R (R (R Z5638 u26 26) u90 90) u106 106) u112 112),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z2946,Z7145,Z2946,Z2946⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4372 u26 26) u87 87) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1400,(R Z5223 u87 87),Z1400,Z1400⟩,⟨(R (R u45 Z2312 45) u46 46),Z5811,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7475,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z4577,(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1583,Z5362,Z1583,Z1583⟩,⟨(R u113 Z2617 113),Z6819,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,(R Z7653 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1007,(R (R (R Z4805 u8 8) u22 22) u102 102),Z1007,Z1007⟩,⟨(R u43 Z1802 43),(R Z5550 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2801,(R (R Z6958 u64 64) u70 70),Z2801,Z2801⟩,⟨Z3688,(R Z7784 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4070 u26 26) u90 90),Z174,Z174⟩,⟨Z1219,(R (R Z4974 u87 87) u112 112),Z1219,Z1219⟩,⟨(R Z2072 u8 8),(R Z5664 u102 102),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u43 Z3002 43),(R Z7190 u74 74),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4421 u26 26) u90 90),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1433,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1433,Z1433⟩,⟨(R u113 Z2506 113),Z6005,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7525,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4648 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,(R (R (R Z5432 u22 22) u26 26) u90 90),Z1614,Z1614⟩,⟨Z2661,Z6845,Z2661,Z2661⟩,⟨Z3525,Z7676,Z3525,Z3525⟩⟩,⟨⟨Z1029,(R (R (R (R Z4832 u8 8) u26 26) u90 90) u106 106),Z1029,Z1029⟩,⟨Z1858,(R (R Z5589 u26 26) u90 90),Z1858,Z1858⟩,⟨(R Z2838 u87 87),(R (R Z7003 u70 70) u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨Z3762,(R Z7814 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3825,(R Z7848 u64 64),(R u65 Z30 65)⟩,⟨Z1076,(R Z4865 u8 8),Z1076,Z1076⟩,⟨Z1888,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1888,Z1888⟩,⟨Z2870,(R Z7031 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z213 1),Z4216,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,Z5014,Z1292,Z1292⟩,⟨(R u43 Z2223 43),(R Z5743 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3075 u64 64),Z7424,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4452 u26 26) u90 90) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1468,(R Z5293 u112 112),Z1468,Z1468⟩,⟨(R u49 Z2529 49),(R Z6739 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3339,(R Z7569 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z960,(R Z4768 u8 8),Z960,Z960⟩,⟨(R u80 Z1659 80),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2694 49),(R Z6873 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3595,(R (R Z7740 u64 64) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4886 u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1968 u46 46),(R (R (R (R Z5626 u26 26) u90 90) u102 102) u106 106),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2886,Z7095,Z2886,Z2886⟩⟩,⟨⟨(R Z323 u8 8),(R Z4296 u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1384,(R Z5056 u126 126),Z1384,Z1384⟩,⟨(R u43 Z2248 43),(R Z5780 u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3100,(R Z7456 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z615 u74 74),(R Z4484 u102 102),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5339 u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2576 49),Z6790,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3412,Z7618,Z3412,Z3412⟩⟩,⟨⟨Z995,(R Z4787 u8 8),Z995,Z995⟩,⟨Z1753,(R Z5531 u87 87),Z1753,Z1753⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z6934 u70 70),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,⟨Z3635,(R Z7768 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3926,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1163,(R Z4935 u126 126),Z1163,Z1163⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R (R Z5642 u26 26) u90 90) u106 106),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z2958,(R Z7157 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z387 80),(R Z4381 u87 87),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1410,(R (R Z5230 u87 87) u112 112),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5831 u102 102) u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7482 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4589 u102 102),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1587,(R Z5377 u112 112),Z1587,Z1587⟩,⟨Z2634,Z6823,Z2634,Z2634⟩,⟨Z3491,(R Z7657 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z1017,(R (R (R Z4820 u8 8) u87 87) u106 106),Z1017,Z1017⟩,⟨(R u107 Z1819 107),(R (R Z5559 u87 87) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2809,(R Z6976 u70 70),Z2809,Z2809⟩,⟨Z3712,(R (R Z7790 u64 64) u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z180,Z4088,Z180,Z180⟩,⟨Z1238,(R (R Z4981 u26 26) u90 90),Z1238,Z1238⟩,⟨Z2094,(R Z5670 u126 126),Z2094,Z2094⟩,⟨(R u43 Z3011 43),(R (R Z7237 u64 64) u74 74),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z463,(R (R Z4425 u26 26) u90 90),Z463,Z463⟩,⟨Z1444,(R Z5253 u112 112),Z1444,Z1444⟩,⟨(R u113 Z2511 113),(R Z6713 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3308,(R Z7533 u94 94),Z3308,Z3308⟩⟩,⟨⟨(R Z906 u22 22),(R Z4692 u106 106),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1622 u87 87),(R (R (R Z5436 u22 22) u26 26) u90 90),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2668,(R Z6849 u94 94),Z2668,Z2668⟩,⟨Z3546,(R Z7681 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z1033,(R (R (R (R Z4836 u8 8) u26 26) u90 90) u126 126),Z1033,Z1033⟩,⟨Z1863,(R (R (R Z5593 u26 26) u90 90) u112 112),Z1863,Z1863⟩,⟨Z2843,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2843,Z2843⟩,⟨Z3767,Z7820,Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28060 ok28060)
