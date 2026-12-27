import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s26814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902529118) (lf 57349) (lf 57349)) (node (lf 87421577519247) (lf 123155503644696) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356228145) (lf 8781587002582412951560) (lf 35738356228145) (lf 35738356228145)) (node (lf 761933) (lf 1153051258925187122) (lf 761933) (lf 761933))) (node (node (lf 84122371432581) (lf 3440927) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716705222823) (lf 7527172396562072010796) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455598217) (lf 6125057700878335901710) (lf 114912455598217) (lf 114912455598217)) (lf 16443547813)) (node (node (lf 10671497359) (lf 3244369) (lf 10671497359) (lf 10671497359)) (node (lf 11879669903) (lf 139651399532616) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412365) (lf 828759099197292592) (lf 53331750412365) (lf 53331750412365)) (lf 110016824868412175078228012)) (node (node (lf 83572884127876) (lf 86871082516496) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228325415) (lf 950373881993625642) (lf 4228325415) (lf 4228325415)) (node (lf 974937) (lf 8560118002699601379364) (lf 974937) (lf 974937)) (lf 8892402629997261095088))) (node (node (node (lf 1409359877) (lf 141304358904001) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745617040) (lf 1294366) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953460897) (lf 1062937482385784844) (lf 12953460897) (lf 12953460897)) (lf 1826975)) (node (node (lf 1138699) (lf 3195179) (lf 1138699) (lf 1138699)) (node (lf 6789194545579406164104) (lf 116561655005256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980235) (lf 7010510426915794632724) (lf 13758980235) (lf 13758980235)) (lf 9076870068535266164902)) (node (node (lf 44531361882121) (lf 3514795) (lf 44531361882121) (lf 44531361882121)) (node (lf 16040386703) (lf 138554572243056) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192721) (lf 936849888300892216) (lf 62128917192721) (lf 62128917192721)) (lf 9298240007368015970476)) (node (node (lf 10671546503) (lf 102264245534736) (lf 10671546503) (lf 10671546503)) (node (lf 105565532782744) (lf 140751649931332) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728663) (lf 8560118003799113007142) (lf 1728663) (lf 1728663)) (lf 1675403390463279188))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 125355601207428) (lf 94569274638376) (lf 125355601207428) (lf 125355601207428)) (node (lf 112713432342661) (lf 8707628891700623392780) (lf 112713432342661) (lf 112713432342661)) (lf 876645)) (node (node (lf 3020005387) (lf 3359035) (lf 3020005387) (lf 3020005387)) (node (lf 15772115115) (lf 131955623329876) (lf 15772115115) (lf 15772115115)) (node (lf 112713566560397) (lf 855774099891798052) (lf 112713566560397) (lf 112713566560397)) (lf 1080992019110461640)) (node (node (lf 114910844559503) (lf 3211631) (lf 114910844559503) (lf 114910844559503)) (node (lf 11215908654132547092496) (lf 950352989795991572) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085556881) (lf 140751448309840) (lf 123709085556881) (lf 123709085556881)) (lf 17114718439)) (node (node (lf 119309428007049) (lf 86871619387416) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980123835) (lf 792721504474628104) (lf 16980123835) (lf 16980123835)) (node (lf 14564368537) (lf 7674674290458467172394) (lf 14564368537) (lf 14564368537)) (lf 2056315))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 116559507521576) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 1153025967607234572) (lf 13893165191) (lf 13893165191)) (lf 7047258181)) (node (node (lf 918828891648401546) (lf 3342661) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611234469) (lf 113262180548666) (lf 11611234469) (lf 11611234469)) (node (lf 1695823) (lf 1062940782262845478) (lf 1695823) (lf 1695823)) (lf 16846282987)) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 950363985986175012) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728659) (lf 6789167521225479897124) (lf 1728659) (lf 1728659)) (lf 132507192074449)) (node (node (lf 12550627475) (lf 131951596797976) (lf 12550627475) (lf 12550627475)) (node (lf 4228341791) (lf 8560036922513145774088) (lf 4228341791) (lf 4228341791)) (node (lf 2056413) (lf 1153019372953288752) (lf 2056413) (lf 2056413)) (lf 1711436586065756268)))) (node (node (node (node (lf 155655) (lf 115457101795695841518534718) (lf 155655) (lf 155655)) (node (lf 8191210140627843072142) (lf 92369580261406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047669808) (lf 720657313635139596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 8707800052675719594040) (lf 16980386013) (lf 16980386013))) (node (node (lf 110511187370117) (lf 3178789) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160359) (lf 123156845821996) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 738678309751390228) (lf 128107132035209) (lf 128107132035209)) (lf 7449944167)) (node (node (lf 113810124955787) (lf 3473751) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040468647) (lf 138552156323916) (lf 16040468647) (lf 16040468647)) (node (lf 62127843434569) (lf 1044931881311469616) (lf 62127843434569) (lf 62127843434569)) (lf 130307900154029)) (node (node (lf 116558232961156) (lf 8855193839290336739344) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512784544570589206) (lf 1098994318964588586) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 679959) (lf 1153025969217847332) (lf 679959) (lf 679959)) (lf 1990771))) (node (node (node (lf 2483134469) (lf 141304224555201) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453030032) (lf 102265185058846) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 141300197695665) (lf 6493992581253686394892) (lf 141300197695665) (lf 141300197695665)) (lf 1585320401457348696)) (node (node (lf 5033517067) (lf 3391789) (lf 5033517067) (lf 5033517067)) (node (lf 8560118009301034123400) (lf 113263388508236) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551710733) (lf 8781442893991406600212) (lf 59928551710733) (lf 59928551710733)) (lf 13282160193960349040712)) (node (node (lf 10035389090457605750796) (lf 3228003) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1071953479747289230) (lf 1004393985495842824) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178595533) (lf 1098979474886524984) (lf 132505178595533) (lf 132505178595533)) (lf 62129856897103)) (node (node (lf 10330573011789929414664) (lf 109960827043856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957843482) (lf 720652915320127496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1630359) (lf 8781532975879558823974) (lf 1630359) (lf 1630359)) (lf 138554908754148))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 1324114368224616454) (lf 116559507521576) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 125908377182341) (lf 7010555458514021908492) (lf 125908377182341) (lf 125908377182341)) (lf 942187)) (node (node (lf 42334217707533) (lf 3375425) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131661) (lf 131956428636256) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 1062939682751217700) (lf 121510062301325) (lf 121510062301325)) (lf 1080992019110232232)) (node (node (lf 97317584773261) (lf 3482023) (lf 97317584773261) (lf 97317584773261)) (node (lf 91882494649641645356941328) (lf 122606553661476) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132505178546321) (lf 140753058922600) (lf 132505178546321) (lf 132505178546321)) (lf 62129856946281)) (node (node (lf 7969822186296669536392) (lf 92369177608216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138551351525548) (lf 1062937482117349384) (lf 138551351525548) (lf 138551351525548)) (node (lf 761931) (lf 1153025969620500522) (lf 761931) (lf 761931)) (lf 8523833451))) (node (node (node (lf 40134926082057) (lf 3227925) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 131952670539816) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 1153049057351761932) (lf 57729796874309) (lf 57729796874309)) (lf 7315693605)) (node (node (lf 43431850270731) (lf 3293515) (lf 43431850270731) (lf 43431850270731)) (node (lf 130303739125901) (lf 131953878499386) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 792727003643379754) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15772246187)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827363070096) (lf 1098994318561935396) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 102762974726248130400632852) (lf 6567833613938326896676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507191877809)) (node (node (lf 1279072873453092876) (lf 102264782405656) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953575611) (lf 7674638242969750470664) (lf 12953575611) (lf 12953575611)) (node (lf 1728667) (lf 8560118009296671146032) (lf 1728667) (lf 1728667)) (lf 17249050875)))) (node (node (node (node (lf 1138821) (lf 9445881521099733975230) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 94568603549726) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575585) (lf 765699906978791436) (lf 12953575585) (lf 12953575585)) (node (lf 1135030266232471756) (lf 1153049060707205182) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 110512261177481) (lf 3309861) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289445) (lf 109963645616186) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 828750302298963988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 6912794663)) (node (node (lf 13892837519) (lf 3440987) (lf 13892837519) (lf 13892837519)) (node (lf 12819194023) (lf 131955220676686) (lf 12819194023) (lf 12819194023)) (node (lf 62127843434513) (lf 140749300826160) (lf 62127843434513) (lf 62127843434513)) (lf 132507057627309)) (node (node (lf 2080579607) (lf 109960827043856) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 950367285326413872) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038938879508502) (lf 1153035864822644772) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443662515))) (node (node (node (lf 4630814725) (lf 1157564759124213952) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923201055662084) (lf 109961766567966) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1613893) (lf 8707601870102859120652) (lf 1613893) (lf 1613893)) (lf 141302345441441)) (node (node (lf 13624254603) (lf 3326257) (lf 13624254603) (lf 13624254603)) (node (lf 1342104577746755594) (lf 138552156323916) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 59928551661581) (lf 1153022669609173012) (lf 59928551661581) (lf 59928551661581)) (lf 13282160193960348811304)) (node (node (lf 88520417992845) (lf 3211625) (lf 88520417992845) (lf 88520417992845)) (node (lf 1450033) (lf 1004417075240370184) (lf 1450033) (lf 1450033)) (node (lf 114912858284177) (lf 1071961175657136190) (lf 114912858284177) (lf 114912858284177)) (lf 13503584177088541573222)) (node (node (lf 84122774184073) (lf 113259361976336) (lf 84122774184073) (lf 84122774184073)) (node (lf 16845889723) (lf 8559919828922833928200) (lf 16845889723) (lf 16845889723)) (node (lf 6510288981) (lf 6789194546121779052586) (lf 6510288981) (lf 6510288981)) (lf 138554908639444))) (node (node (node (lf 4765048839) (lf 3326217) (lf 4765048839) (lf 4765048839)) (node (lf 26940786663461) (lf 139649252048936) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276696404100) (lf 6789203536828359393292) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1990885)) (node (node (lf 112709673787531) (lf 3506497) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964941) (lf 1966192) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 765703206855852070) (lf 130305886822541) (lf 130305886822541)) (lf 7315742795)) (node (node (lf 114909770817673) (lf 3252619) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953460905) (lf 122607358967856) (lf 12953460905) (lf 12953460905)) (node (lf 8855446076609906966672) (lf 140753461575790) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856913457)) (node (node (lf 253979) (lf 9371720692151699734552) (lf 253979) (lf 253979)) (node (lf 16913006764) (lf 6493992579054663139336) (lf 16913006764) (lf 16913006764)) (node (lf 679963) (lf 1153035865225297962) (lf 679963) (lf 679963)) (lf 17114816755))) (node (node (node (lf 79791760605869319544422404) (lf 3424537) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 105564659515436) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877828) (lf 738678309348737038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906709733)) (node (node (lf 43432789794827) (lf 3490125) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304007577741) (lf 109964048269376) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 882798996190953514) (lf 131405666967695) (lf 131405666967695)) (lf 68727060930661)) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12483715218) (lf 1004399485067329574) (lf 12483715218) (lf 12483715218)) (node (lf 134704470204565) (lf 8707655926492527198244) (lf 134704470204565) (lf 134704470204565)) (lf 141303419347153)) (node (node (lf 156136825323532) (lf 8265060162915189489688) (lf 156136825323532) (lf 156136825323532)) (node (lf 17114341567) (lf 7674674271766769500168) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 1153029268558086192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17249050869)))) (node (node (node (node (lf 1204363) (lf 141304359002353) (lf 1204363) (lf 1204363)) (node (lf 106113677861009) (lf 113260301500446) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744825) (lf 855771899526365196) (lf 141300197744825) (lf 141300197744825)) (node (lf 778271) (lf 1153051260938453072) (lf 778271) (lf 778271))) (node (node (lf 7379454313395251101828) (lf 3227943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 139650460008506) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302231115) (lf 1044923084413141012) (lf 5302231115) (lf 5302231115)) (lf 15638257831)) (node (node (lf 26939175854093) (lf 3408225) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040583339) (lf 139652204838996) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395921) (lf 1062947379332612146) (lf 53331750395921) (lf 53331750395921)) (lf 139104127393965)) (node (node (lf 10268893331) (lf 131951059927056) (lf 10268893331) (lf 10268893331)) (node (lf 12886417576) (lf 140752455073840) (lf 12886417576) (lf 12886417576)) (node (lf 2023641) (lf 6567806593440074252326) (lf 2023641) (lf 2023641)) (lf 2007157))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 123155906297886) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940561512800755716) (lf 6494019602851450667020) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 9445746397716005191840)) (node (node (lf 13624500363) (lf 3359031) (lf 13624500363) (lf 13624500363)) (node (lf 1342130966965346314) (lf 1687630) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 100344827939109294114897932) (lf 765702107344224292) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132506789388489)) (node (node (lf 97316511015049) (lf 3244397) (lf 97316511015049) (lf 97316511015049)) (node (lf 62125695672337) (lf 140751649472524) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556937) (lf 1062957274937262148) (lf 123709085556937) (lf 123709085556937)) (lf 140203907735759)) (node (node (lf 101715094446217) (lf 131951059927056) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550758555) (lf 7674512142180183867400) (lf 12550758555) (lf 12550758555)) (node (lf 6510288921) (lf 6789203553321033809962) (lf 6510288921) (lf 6510288921)) (lf 1040503))) (node (node (node (lf 13355786375) (lf 3326221) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061863) (lf 112161460944936) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302181895) (lf 7674674273965792755724) (lf 5302181895) (lf 5302181895)) (lf 133056612319460)) (node (node (lf 112711552835717) (lf 3195205) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403915789) (lf 139654889193596) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 855775199403425830) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040960235)) (node (node (lf 7674638247921714299016) (lf 3375485) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16174686353) (lf 1004393987374891044) (lf 16174686353) (lf 16174686353)) (node (lf 942163) (lf 8781397866791225835556) (lf 942163) (lf 942163)) (lf 62129722499121)) (node (node (lf 3959676955) (lf 112160387203096) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956091) (lf 1153011673687425032) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 1153052357899960362) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16846250171))) (node (node (node (lf 92918464454791) (lf 3490077) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121824421) (lf 1409068) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 828750301896310798) (lf 128106595147973) (lf 128106595147973)) (lf 16443613413)) (node (node (lf 87420906365067) (lf 3440975) (lf 87420906365067) (lf 87420906365067)) (node (lf 15906218125) (lf 8855365006862502707272) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092566125265038) (lf 1071950180540858410) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68726792233005)) (node (node (lf 5704458261) (lf 8264825971336519286800) (lf 5704458261) (lf 5704458261)) (node (lf 133053390676114) (lf 950357389318963242) (lf 133053390676114) (lf 133053390676114)) (node (lf 9002984002601856041108) (lf 8707664933691781955620) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141303419314353)) (node (node (lf 10551960982613777399822) (lf 113259898847256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551866527) (lf 1153025967338799112) (lf 140200551866527) (lf 140200551866527)) (node (lf 794717) (lf 1153055656837546032) (lf 794717) (lf 794717)) (lf 16980549853))))) (node (node (node (node (node (lf 90117) (lf 14093884496544902398014) (lf 90117) (lf 90117)) (node (lf 8191075032088930599054) (lf 131951596797976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 9002947931467330224136) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1024093) (lf 7674701319752812838968) (lf 1024093) (lf 1024093))) (node (node (lf 92918464454789) (lf 3473695) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824393) (lf 7822320301741961707564) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906181) (lf 8560036925811680657422) (lf 128107668906181) (lf 128107668906181)) (lf 15369543845)) (node (node (lf 113810124972175) (lf 3391829) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040468651) (lf 116561923440716) (lf 16040468651) (lf 16040468651)) (node (lf 62127843434573) (lf 855780696961564720) (lf 62127843434573) (lf 62127843434573)) (lf 132507057873101)) (node (node (lf 954846693886673028) (lf 7600815242275805528080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228276263) (lf 1044951123436044330) (lf 4228276263) (lf 4228276263)) (node (lf 729111) (lf 8707691955289546227748) (lf 729111) (lf 729111)) (lf 9445818464107209818288))) (node (node (node (lf 2483101701) (lf 141304358772929) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453079192) (lf 138549069316126) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17248559281) (lf 1098966279404814348) (lf 17248559281) (lf 17248559281)) (lf 1843297)) (node (node (lf 1006739467) (lf 3244331) (lf 1006739467) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 1638472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1053955576194228362) (lf 6789167512429386874900) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1908841)) (node (node (lf 44533509398541) (lf 3539297) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040583311) (lf 139654083887216) (lf 16040583311) (lf 16040583311)) (node (lf 101553901283135817486237712) (lf 1044936279357980728) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 105562780467216) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 140753327874156) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 8707691956389057855526) (lf 1827015) (lf 1827015)) (lf 13724936101522781798484))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642884) (lf 94569274638376) (lf 125355869642884) (lf 125355869642884)) (node (lf 117111478853765) (lf 1153014972490792972) (lf 117111478853765) (lf 117111478853765)) (lf 942181)) (node (node (lf 1140957189) (lf 3391803) (lf 1140957189) (lf 1140957189)) (node (lf 1053944578930204810) (lf 1736788) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 130305886871693) (lf 882795697656070180) (lf 130305886871693) (lf 130305886871693)) (lf 1080992019110461608)) (node (node (lf 88520417976457) (lf 3244399) (lf 88520417976457) (lf 88520417976457)) (node (lf 11216124835161333661736) (lf 950356288330924052) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178579089) (lf 1062977066146562152) (lf 132505178579089) (lf 132505178579089)) (lf 17114718415)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980074669) (lf 882793497022201864) (lf 16980074669) (lf 16980074669)) (node (lf 15101272265) (lf 8560118005998136262698) (lf 15101272265) (lf 15101272265)) (lf 8523849851))) (node (node (node (lf 22541666230281) (lf 3375377) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 8855446054063609479208) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035941177416278150) (lf 1153029266142167052) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7047258149)) (node (node (lf 918828891447050372) (lf 3375433) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125925) (lf 9298086856935755857978) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806795) (lf 1071947981517602854) (lf 61028331806795) (lf 61028331806795)) (lf 16040943819)) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 106114751733905) (lf 1004407181514620964) (lf 106114751733905) (lf 106114751733905)) (node (lf 1744981) (lf 7010528450110397169700) (lf 1744981) (lf 1744981)) (lf 132507192074417)) (node (node (lf 12550627467) (lf 1245208) (lf 12550627467) (lf 12550627467)) (node (lf 8523341883) (lf 1153012773199069192) (lf 8523341883) (lf 8523341883)) (node (lf 1810587) (lf 7010591507102250238000) (lf 1810587) (lf 1810587)) (lf 1711436586065756252)))) (node (node (node (node (lf 155659) (lf 141304358985975) (lf 155659) (lf 155659)) (node (lf 8191210140077751713934) (lf 7527028273677414498334) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926222979120) (lf 1153002877862707212) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 1153035866164822072) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261111941) (lf 3195173) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402121) (lf 131952938975276) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 747685509006147604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7047274535)) (node (node (lf 10671480967) (lf 3490135) (lf 10671480967) (lf 10671480967)) (node (lf 12819243151) (lf 139651667968076) (lf 12819243151) (lf 12819243151)) (node (lf 44535523123217) (lf 1062946279820984368) (lf 44535523123217) (lf 44535523123217)) (lf 132507057823949)) (node (node (lf 116558434312324) (lf 92368640737296) (lf 116558434312324) (lf 116558434312324)) (node (lf 11437512784544167936022) (lf 140751649718314) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 974919) (lf 7674728330355460833316) (lf 974919) (lf 974919)) (lf 7852679219))) (node (node (node (lf 4630618117) (lf 141303419248833) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 9371783745845017919518) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 6567779557548658819084) (lf 141300197695649) (lf 141300197695649)) (lf 1585320401457348688)) (node (node (lf 9597722763) (lf 3178801) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034107016) (lf 116561923440716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928820162629) (lf 1153018271562596372) (lf 59928820162629) (lf 59928820162629)) (lf 13282160193960349040680)) (node (node (lf 10035389090457605750792) (lf 3309923) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1071961176731369614) (lf 950352988990685192) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912858316945) (lf 140749837697080) (lf 114912858316945) (lf 114912858316945)) (lf 69826572574799)) (node (node (lf 10330573028832560988180) (lf 112159850332176) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819325107) (lf 6124949611188743929864) (lf 12819325107) (lf 12819325107)) (node (lf 2023575) (lf 8781695105466144456742) (lf 2023575) (lf 2023575)) (lf 138554908754132))) (node (node (node (lf 1006706695) (lf 3178761) (lf 1006706695) (lf 1006706695)) (node (lf 15503515783) (lf 123156577386536) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276964864197) (lf 8560081960708442816524) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1594336947366314084)) (node (node (lf 5167751181) (lf 3408193) (lf 5167751181) (lf 5167751181)) (node (lf 59926672416811) (lf 1835104) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 1071946882005975076) (lf 130306155323533) (lf 130306155323533)) (lf 1080992018976014504)) (node (node (lf 114909770817677) (lf 3178869) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953460909) (lf 116009886548010) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353681) (lf 1071986464424575084) (lf 132506252353681) (lf 132506252353681)) (lf 62129856946257)) (node (node (lf 7969822190145161576584) (lf 94568200896536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16913006778) (lf 1098966279136378888) (lf 16913006778) (lf 16913006778)) (node (lf 1007709) (lf 7674728333653995716650) (lf 1007709) (lf 1007709)) (lf 8523833403))) (node (node (node (lf 79790579942186610048679940) (lf 3277077) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 138549740404776) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 1153051256375050252) (lf 44535120437257) (lf 44535120437257)) (lf 7852564549)) (node (node (lf 17043571204103) (lf 3375437) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879686309) (lf 138550948364346) (lf 11879686309) (lf 11879686309)) (node (lf 100948774286038799349235726) (lf 801734202898137130) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9224444023324234301610)) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 140751649669156) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 6789194542823244169252) (lf 134704738771141) (lf 134704738771141)) (lf 141303419347177)) (node (node (lf 156136825372692) (lf 105563317338136) (lf 156136825372692) (lf 156136825372692)) (node (lf 106115691405471) (lf 8560081958509419560968) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 8707691961886615994416) (lf 2056395) (lf 2056395)) (lf 16980599029)))) (node (node (node (node (lf 1204357) (lf 9445881521099197104318) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 102265185058846) (lf 106113677910161) (lf 106113677910161)) (node (lf 17248559295) (lf 792721504743063564) (lf 17248559295) (lf 17248559295)) (node (lf 794719) (lf 1153051259730493502) (lf 794719) (lf 794719))) (node (node (lf 110512261243017) (lf 3326245) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 113262180548666) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 855771900063236116) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040927463)) (node (node (lf 7600770206283894702214) (lf 3490139) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11476983951) (lf 139651802185806) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 828760198708920370) (lf 53331750395977) (lf 53331750395977)) (lf 139104127590605)) (node (node (lf 1677910023) (lf 112159850332176) (lf 1677910023) (lf 1677910023)) (node (lf 3825541145) (lf 1044957720908464176) (lf 3825541145) (lf 3825541145)) (node (lf 1777875) (lf 1153049058962374692) (lf 1777875) (lf 1777875)) (lf 16577880243))) (node (node (node (lf 9463472261) (lf 1157564758318907584) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069458231300) (lf 112160789856286) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 46734412161093) (lf 1153011673955860492) (lf 46734412161093) (lf 46734412161093)) (lf 141302345375905)) (node (node (lf 10403045515) (lf 3162419) (lf 10403045515) (lf 10403045515)) (node (lf 1342130966965354539) (lf 139651667968076) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 100344827939109294114947140) (lf 1153025968144105492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13282160193960214593576)) (node (node (lf 97316511015053) (lf 3309929) (lf 97316511015053) (lf 97316511015053)) (node (lf 62125695672361) (lf 950352989259120652) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353743) (lf 140750240350270) (lf 132506252353743) (lf 132506252353743)) (lf 13503521126143666995278)) (node (node (lf 101715094462613) (lf 9298086833846011674640) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824107) (lf 720654014831771656) (lf 12550824107) (lf 12550824107)) (node (lf 5973385289) (lf 7010555475006696325162) (lf 5973385289) (lf 5973385289)) (lf 2023543))) (node (node (node (lf 9597689991) (lf 3178765) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 102265856147496) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276964839556) (lf 7010564465713276665868) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1925351)) (node (node (lf 95117487743109) (lf 3522881) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 139654083887216) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 792724804620124198) (lf 130306960629901) (lf 130306960629901)) (lf 7315742763)) (node (node (lf 114910844559497) (lf 3449251) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879653521) (lf 104464342736958) (lf 11879653521) (lf 11879653521)) (node (lf 8855446076609906933904) (lf 6494001601647080685604) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 62129856716849)) (node (node (lf 221203) (lf 102264782405656) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 6789140484234552836104) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 9003056036550084984874) (lf 1007691) (lf 1007691)) (lf 17114816747))) (node (node (node (lf 79791760605869320014209030) (lf 3375389) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 112161729380396) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 747685508603494414) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443580645)) (node (node (lf 43432789794823) (lf 3539277) (lf 43432789794823) (lf 43432789794823)) (node (lf 11611185293) (lf 113262583201856) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297862) (lf 936842191719497770) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727060930637)) (node (node (lf 1220629) (lf 83572547584016) (lf 1220629) (lf 1220629)) (node (lf 16241868979) (lf 1004403883113906214) (lf 16241868979) (lf 16241868979)) (node (lf 9003002018649834406084) (lf 1153018272636338212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419347121)) (node (node (lf 1302559) (lf 8855355973274968883224) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 8560117987306438590472) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 1153035865627951152) (lf 6510321749) (lf 6510321749)) (lf 17249050861)))) (node (node (node (node (lf 80273610948740) (lf 141304359002337) (lf 80273610948740) (lf 80273610948740)) (node (lf 123705863905425) (lf 116558836432926) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953526449) (lf 882793497290637324) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 1153051262549065832) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793297612932) (lf 3309863) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521225897) (lf 1572928) (lf 128105521225897) (lf 128105521225897)) (node (lf 12175328513094859710474) (lf 1062937482922655764) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16040911015)) (node (node (lf 26939175854089) (lf 3440993) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040419471) (lf 131956428636256) (lf 16040419471) (lf 16040419471)) (node (lf 62127843418129) (lf 140749435043890) (lf 62127843418129) (lf 62127843418129)) (lf 9298240007368016167116)) (node (node (lf 10671562903) (lf 1179664) (lf 10671562903) (lf 10671562903)) (node (lf 12886417560) (lf 1044957721445335096) (lf 12886417560) (lf 12886417560)) (node (lf 1777815) (lf 6789194543922755797030) (lf 1777815) (lf 1777815)) (lf 68727329415253))) (node (node (node (lf 10000375941) (lf 3195139) (lf 10000375941) (lf 10000375941)) (node (lf 94569275629700) (lf 131951999451166) (lf 94569275629700) (lf 94569275629700)) (node (lf 11953940565910847266820) (lf 6567806579146423091212) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 9445746397716005126304)) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 138552290541646) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323595) (lf 792723705108496420) (lf 130306155323595) (lf 130306155323595)) (lf 132506789388457)) (node (node (lf 114908697059465) (lf 3309933) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416572945) (lf 140752454778892) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178579145) (lf 1044949473497514064) (lf 132505178579145) (lf 132505178579145)) (lf 17114734831)) (node (node (lf 119307280490633) (lf 138548129792016) (lf 119307280490633) (lf 119307280490633)) (node (lf 16845856939) (lf 738678308946083848) (lf 16845856939) (lf 16845856939)) (node (lf 5973286937) (lf 7010564482205951082538) (lf 5973286937) (lf 5973286937)) (lf 17114783987))) (node (node (node (lf 11208351879) (lf 3162383) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 9371864816135868874792) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893181639) (lf 8707691942095406694412) (lf 13893181639) (lf 13893181639)) (lf 1876069)) (node (node (lf 774698310208405636) (lf 3227973) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532857727317475340) (lf 109963645616186) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 882796797167697958) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846266603)) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106114751766697) (lf 950352990869733412) (lf 106114751766697) (lf 106114751766697)) (node (lf 679955) (lf 1153012775078117412) (lf 679955) (lf 679955)) (lf 62129454063665)) (node (node (lf 10671579283) (lf 113259898847256) (lf 10671579283) (lf 10671579283)) (node (lf 4362592287) (lf 6494001586253917896712) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 1153055656434892842) (lf 1827037) (lf 1827037)) (lf 9372081034555501134010))) (node (node (node (lf 110510650499207) (lf 3522845) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168335525) (lf 138550008840236) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 855771899660582926) (lf 128107132035271) (lf 128107132035271)) (lf 15906676933)) (node (node (lf 9731956875) (lf 3457359) (lf 9731956875) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 113263120072776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 1098971778305130538) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 110016824881924623630630988)) (node (node (lf 10182981044251920580612) (lf 8855121781696298680336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228325427) (lf 950360687853895722) (lf 4228325427) (lf 4228325427)) (node (lf 9003002017000365523092) (lf 1153019372147982372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132506789224625)) (node (node (lf 10551960982613777367054) (lf 8855392002071987912728) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 7674728314962298044424) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 8707691962986127622194) (lf 6241820749) (lf 6241820749)) (lf 16980484317))))) (node (node (node (node (node (lf 155653) (lf 14093884496544365527102) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 138548666662936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028280) (lf 1153035862943596552) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 8707718987882426777656) (lf 15101305045) (lf 15101305045))) (node (node (lf 110510650499205) (lf 3490079) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104984289447) (lf 7822338316140471222316) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595131529) (lf 8781397854696597929998) (lf 128106595131529) (lf 128106595131529)) (lf 9003074085041038983332)) (node (node (lf 13892722831) (lf 3359063) (lf 13892722831) (lf 13892722831)) (node (lf 12819243175) (lf 123158993305676) (lf 12819243175) (lf 12819243175)) (node (lf 44535523155985) (lf 882802294725836848) (lf 44535523155985) (lf 44535523155985)) (lf 132507057873069)) (node (node (lf 116558434312338) (lf 7822176171160722800656) (lf 116558434312338) (lf 116558434312338)) (node (lf 11437512784544570687510) (lf 1062965521945559082) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 680007) (lf 1153022670682914852) (lf 680007) (lf 680007)) (lf 9445818464106941382832))) (node (node (node (lf 4630585349) (lf 141304224686305) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453079184) (lf 139648580960286) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 17248559265) (lf 140748226920460) (lf 17248559265) (lf 17248559265)) (lf 12986944728738600517712)) (node (node (lf 2885787659) (lf 3309867) (lf 2885787659) (lf 2885787659)) (node (lf 8560081976655523119240) (lf 138551887888456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 8560054943508725055508) (lf 1679437) (lf 1679437)) (lf 62129454227529)) (node (node (lf 44533509398537) (lf 3162467) (lf 44533509398537) (lf 44533509398537)) (node (lf 855780697633505422) (lf 139654889193596) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858317001) (lf 1062950677867495480) (lf 114912858317001) (lf 114912858317001)) (lf 9298240007367613317292)) (node (node (lf 31337759285257) (lf 7527172381168909221904) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115755) (lf 140753462091886) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023647) (lf 1153025969352065062) (lf 2023647) (lf 2023647)) (lf 1675407238955302996))) (node (node (node (lf 13221798021) (lf 3293443) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 6567833600744187363340) (lf 125908377247941) (lf 125908377247941)) (lf 876647)) (node (node (lf 3020038157) (lf 3506491) (lf 3020038157) (lf 3020038157)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 936838893184614436) (lf 130306155323589) (lf 130306155323589)) (lf 8855486620552901755048)) (node (node (lf 97316510998665) (lf 3285391) (lf 97316510998665) (lf 97316510998665)) (node (lf 11216124826914660876304) (lf 140751649538068) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353737) (lf 1071984265401319528) (lf 132506252353737) (lf 132506252353737)) (lf 9372026984762366017742)) (node (node (lf 7969714099905612644488) (lf 7527028270378879615000) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980123821) (lf 936836692550746120) (lf 16980123821) (lf 16980123821)) (node (lf 15101272217) (lf 8707691958588081111082) (lf 15101272217) (lf 15101272217)) (lf 8389615675))) (node (node (node (lf 40133852274697) (lf 3457297) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061861) (lf 123156577386536) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 1153035863212032012) (lf 1646665) (lf 1646665)) (lf 7852630117)) (node (node (lf 918828891648401540) (lf 3424585) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611234445) (lf 116560715481146) (lf 11611234445) (lf 11611234445)) (node (lf 61028331806735) (lf 1098969579281874982) (lf 61028331806735) (lf 61028331806735)) (lf 16040943787)) (node (node (lf 3422773267) (lf 3359103) (lf 3422773267) (lf 3422773267)) (node (lf 132503030800529) (lf 950367284521107492) (lf 132503030800529) (lf 132503030800529)) (node (lf 64327135043605) (lf 8707628904894762926116) (lf 64327135043605) (lf 64327135043605)) (lf 141303419363537)) (node (node (lf 837756402512576650) (lf 138548666662936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705567) (lf 7674611221371986198536) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 7231952435987167510576) (lf 1728715) (lf 1728715)) (lf 1711436586065690716)))) (node (node (node (node (lf 1161938600137375748) (lf 141304358985967) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 88521357598865) (lf 92369580261406) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575609) (lf 738678309214519308) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 1153051259327840312) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001391241) (lf 3227941) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716705222821) (lf 138550008840236) (lf 101716705222821) (lf 101716705222821)) (node (lf 7969930299079227113608) (lf 765699907515662356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449927751)) (node (node (lf 113810124955783) (lf 3359067) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040583345) (lf 116562057658446) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192783) (lf 1071953479075741744) (lf 62128917192783) (lf 62128917192783)) (lf 132507057823917)) (node (node (lf 1237015) (lf 94567664025616) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 140752455024682) (lf 1515577) (lf 1515577)) (node (lf 581655) (lf 8560172045895129923620) (lf 581655) (lf 581655)) (lf 16577896691))) (node (node (node (lf 2483200005) (lf 1157564759124345056) (lf 2483200005) (lf 2483200005)) (node (lf 1315075283132653572) (lf 105563719991326) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 141300197630113) (lf 6789140486433576091660) (lf 141300197630113) (lf 141300197630113)) (lf 1585320401457315920)) (node (node (lf 10403029131) (lf 3211569) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 7010564470111323176980) (lf 44535388872717) (lf 44535388872717)) (lf 108807456308923179341512744)) (node (node (lf 10035389090457605734408) (lf 3342691) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1071961176731336846) (lf 1004399483054063624) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085573321) (lf 936853186835775550) (lf 123709085573321) (lf 123709085573321)) (lf 69826438324303)) (node (node (lf 10330573028832560988168) (lf 8265069165716397735952) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819325099) (lf 6493884492663606050824) (lf 12819325099) (lf 12819325099)) (node (lf 9076798002143725928598) (lf 1153051258119880742) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 134706416615636))) (node (node (node (lf 2617319431) (lf 3211529) (lf 2617319431) (lf 2617319431)) (node (lf 126455112851590) (lf 131952670539816) (lf 126455112851590) (lf 126455112851590)) (node (lf 954875284611965060) (lf 8707655913298387664908) (lf 954875284611965060) (lf 954875284611965060)) (lf 1892581)) (node (node (lf 81000834017446539126980612) (lf 3440961) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 138553498501216) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 1098968479770247204) (lf 130306960629957) (lf 130306960629957)) (lf 1925227)) (node (node (lf 114910844559501) (lf 3195253) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879686289) (lf 122606956314666) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966728) (lf 1099008062188847212) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129856946225)) (node (node (lf 7969822190145161560200) (lf 6862963498122637312024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138551351525548) (lf 140748226887688) (lf 138551351525548) (lf 138551351525548)) (node (lf 761883) (lf 8560172049193664806954) (lf 761883) (lf 761883)) (lf 17114833147))) (node (node (node (lf 79791760533807327459983364) (lf 3375385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 139649252048936) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1153055654421626892) (lf 57729259970569) (lf 57729259970569)) (lf 7852564517)) (node (node (lf 43431850270727) (lf 3391821) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879686285) (lf 139650460008506) (lf 11879686285) (lf 11879686285)) (node (lf 100949364644900102929465358) (lf 828755800662409258) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1941613)) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 7718002739) (lf 140752454975524) (lf 7718002739) (lf 7718002739)) (node (lf 121510330671253) (lf 7010555471708161441828) (lf 121510330671253) (lf 121510330671253)) (lf 132507057856721)) (node (node (lf 156136825372684) (lf 7822320290746845429784) (lf 156136825372684) (lf 156136825372684)) (node (lf 140200686117051) (lf 1153018270757289992) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 1153022671488221232) (lf 1663131) (lf 1663131)) (lf 16980599021)))) (node (node (node (node (lf 1138823) (lf 9445881518900173848766) (lf 1138823) (lf 1138823)) (node (lf 123705863954577) (lf 105563719991326) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691389105) (lf 801728703997820940) (lf 106115691389105) (lf 106115691389105)) (node (lf 778319) (lf 1153052359644790852) (lf 778319) (lf 778319))) (node (node (lf 6198790635083801870468) (lf 3162407) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 882793497827508244) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577798375)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 16040419495) (lf 131955623329876) (lf 16040419495) (lf 16040419495)) (node (lf 62127843418185) (lf 936846589766008882) (lf 62127843418185) (lf 62127843418185)) (lf 139104127590573)) (node (node (lf 204823) (lf 113259361976336) (lf 204823) (lf 204823)) (node (lf 1405158271937216536) (lf 1098994319367241776) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1827033) (lf 1153051257985663012) (lf 1827033) (lf 1827033)) (lf 16846315699))) (node (node (node (lf 10000343173) (lf 1157563658807279808) (lf 10000343173) (lf 10000343173)) (node (lf 1315106069726666756) (lf 113260301500446) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 55530505183301) (lf 6494001588452941152268) (lf 55530505183301) (lf 55530505183301)) (lf 9445746397716005191888)) (node (node (lf 11476787339) (lf 3195187) (lf 11476787339) (lf 11476787339)) (node (lf 1342130966025822218) (lf 123159127523406) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 100344237589254090412032012) (lf 1153052356423565332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132506789404873)) (node (node (lf 114908697059469) (lf 3342697) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416605713) (lf 950363984375562252) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573265) (lf 936856485370658884) (lf 123709085573265) (lf 123709085573265)) (lf 140203907735787)) (node (node (lf 101715094462601) (lf 116557896908816) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824091) (lf 7674485120582419595272) (lf 12550824091) (lf 12550824091)) (node (lf 5973385241) (lf 8707655929791062081578) (lf 5973385241) (lf 5973385241)) (lf 8523800691))) (node (node (node (lf 10134560903) (lf 3244301) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 7822320299542938452008) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 8707664920497642422284) (lf 1630279) (lf 1630279)) (lf 1990887)) (node (node (lf 112709673787525) (lf 3547567) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416805) (lf 2064508) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 801732003874881574) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449960523)) (node (node (lf 114910844690577) (lf 3187075) (lf 114910844690577) (lf 114910844690577)) (node (lf 12953460881) (lf 129756533358700) (lf 12953460881) (lf 12953460881)) (node (lf 8855446076609772716176) (lf 6789149506826970382372) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 62129722695761)) (node (node (lf 221195) (lf 105563317338136) (lf 221195) (lf 221195)) (node (lf 4362592315) (lf 7674584199774221926408) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 1153049059365027882) (lf 614427) (lf 614427)) (lf 17114816699))) (node (node (node (lf 79791760605869320014209028) (lf 3391773) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 113261241024556) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 765699907113009166) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638241477)) (node (node (lf 9961376916589078724614) (lf 3359055) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15906218149) (lf 7822338331533634011208) (lf 15906218149) (lf 15906218149)) (node (lf 8191291231262545068174) (lf 1044928582776586282) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727060930605)) (node (node (lf 1677893651) (lf 7526956208386795044880) (lf 1677893651) (lf 1677893651)) (node (lf 16241811602) (lf 1044957720237375526) (lf 16241811602) (lf 16241811602)) (node (lf 8117540287063797563540) (lf 6789203550022498926628) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507057660081)) (node (node (lf 10551960965571011592206) (lf 112160387203096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325087) (lf 1153022668803866632) (lf 12819325087) (lf 12819325087)) (node (lf 6510321741) (lf 1153049059767681072) (lf 6510321741) (lf 6510321741)) (lf 17249050845)))) (node (node (node (node (lf 1089541) (lf 141304359002305) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 123155906297886) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953526433) (lf 936836692819181580) (lf 12953526433) (lf 12953526433)) (node (lf 1827023) (lf 1153052362329145452) (lf 1827023) (lf 1827023))) (node (node (lf 7379454317793767399558) (lf 3326247) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289417) (lf 139650862661696) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893214411) (lf 140748226986004) (lf 13893214411) (lf 13893214411)) (lf 16577781927)) (node (node (lf 44531361898505) (lf 3473761) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819161231) (lf 138553498501216) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192777) (lf 855785095008075832) (lf 62128917192777) (lf 62128917192777)) (lf 9298240007368016167084)) (node (node (lf 10268893319) (lf 138548129792016) (lf 10268893319) (lf 10268893319)) (node (lf 12416516248) (lf 140751649833016) (lf 12416516248) (lf 12416516248)) (node (lf 1728711) (lf 8560081975002093977638) (lf 1728711) (lf 1728711)) (lf 68727329300565))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 125355869667493) (lf 138549069316126) (lf 125355869667493) (lf 125355869667493)) (node (lf 11953940565911115702276) (lf 6789167508031340363788) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 9445746397715736690848)) (node (node (lf 1155085) (lf 3506487) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 139651802185806) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 801730904363253796) (lf 114912724082829) (lf 114912724082829)) (lf 128108474212521)) (node (node (lf 97317584773263) (lf 3342701) (lf 97317584773263) (lf 97317584773263)) (node (lf 62125695639569) (lf 950352989393338382) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912724066449) (lf 1062963872007028816) (lf 114912724066449) (lf 114912724066449)) (lf 16175194319)) (node (node (lf 119309428007061) (lf 139647641436176) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227823600260169882) (lf 747685508200841224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 8707664936990316838954) (lf 15101272277) (lf 15101272277)) (lf 17114783975))) (node (node (node (lf 11208417415) (lf 3211535) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 8855364989270316662824) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503794375) (lf 1153022669072302092) (lf 15503794375) (lf 15503794375)) (lf 7315726437)) (node (node (lf 918813498284261508) (lf 3260741) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11068532859376786243596) (lf 9298059835337991585850) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854107422429315212) (lf 936839992696242214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726091)) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 106114751766673) (lf 1004399484933111844) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 6494019616045590200356) (lf 1745107) (lf 1745107)) (lf 132507192107241)) (node (node (lf 10671579275) (lf 116558433779736) (lf 10671579275) (lf 10671579275)) (node (lf 8523358271) (lf 6789149491433807593480) (lf 8523358271) (lf 8523358271)) (node (lf 1810643) (lf 6789203556619568693296) (lf 1810643) (lf 1810643)) (lf 2072701))) (node (node (node (lf 92919001325703) (lf 3359007) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 139649520484396) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 1062937482520002574) (lf 128106595147913) (lf 128106595147913)) (lf 15906676901)) (node (node (lf 87420906365063) (lf 3539279) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879669927) (lf 131954818023496) (lf 11879669927) (lf 11879669927)) (node (lf 1712209) (lf 140748898172970) (lf 1712209) (lf 1712209)) (lf 110016824881924623630630956)) (node (node (lf 117108257235091) (lf 83572547584016) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825623079) (lf 950363986388828202) (lf 3825623079) (lf 3825623079)) (node (lf 729171) (lf 7010591500505180471332) (lf 729171) (lf 729171)) (lf 141303419117745)) (node (node (lf 86441664369572064459407374) (lf 9371900836136794882072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1144019871287689374) (lf 8560226073697495678984) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 761941) (lf 8707718984583891894322) (lf 761941) (lf 761941)) (lf 9445872513900345131228))))) (node (node (node (node (node (lf 90119) (lf 14093884494345342271550) (lf 90119) (lf 90119)) (node (lf 8191210140627843104910) (lf 139648178307096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926223028272) (lf 720654015100207116) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 1153025970560024632) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001325701) (lf 3522847) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168335497) (lf 112161729380396) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668971721) (lf 1153022669206519822) (lf 128107668971721) (lf 128107668971721)) (lf 1892455)) (node (node (lf 10671480971) (lf 3424599) (lf 10671480971) (lf 10671480971)) (node (lf 11879637135) (lf 131955086458956) (lf 11879637135) (lf 11879637135)) (node (lf 53331750412361) (lf 936845490254381104) (lf 53331750412361) (lf 53331750412361)) (lf 139104127639725)) (node (node (lf 954846693886673028) (lf 8264898028930557345808) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512781245633052694) (lf 1071972721200316458) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 974931) (lf 8707718976887310499876) (lf 974931) (lf 974931)) (lf 9445818463007429755056))) (node (node (node (lf 1409392645) (lf 141304224686273) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671624741008) (lf 7084387480700872769566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115288670369) (lf 6272631652368769122316) (lf 106115288670369) (lf 106115288670369)) (lf 12986944728738600517712)) (node (node (lf 2885804043) (lf 3326251) (lf 2885804043) (lf 2885804043)) (node (lf 8560118005452542083208) (lf 139651399532616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388921869) (lf 1153014973027663892) (lf 44535388921869) (lf 44535388921869)) (lf 62129453998121)) (node (node (lf 10035389073414974177288) (lf 3195235) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1071961176731369638) (lf 1004392885984198664) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085573325) (lf 1071957877122252856) (lf 123709085573325) (lf 123709085573325)) (lf 1957999)) (node (node (lf 10330428896601853558792) (lf 7822320286348798918672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104751532957909018) (lf 140753864646772) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023623) (lf 8560172046994641551398) (lf 2023623) (lf 2023623)) (lf 139104664461525))) (node (node (node (lf 7231862348606289805445) (lf 3326211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6912532487) (lf 112161460944936) (lf 6912532487) (lf 6912532487)) (node (lf 117111747289221) (lf 6789194529629104635916) (lf 117111747289221) (lf 117111747289221)) (lf 942183)) (node (node (lf 5167521805) (lf 3350935) (lf 5167521805) (lf 5167521805)) (node (lf 26941055131685) (lf 139652204838996) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1044925284241702948) (lf 114912724033677) (lf 114912724033677)) (lf 1049465172316979368)) (node (node (lf 114908697043081) (lf 3342703) (lf 114908697043081) (lf 114908697043081)) (node (lf 11216124835161333661712) (lf 116009483894820) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085524113) (lf 1099005863165591656) (lf 123709085524113) (lf 123709085524113)) (lf 1974385)) (node (node (lf 7969822190145161576596) (lf 7822176175558769311768) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12886425772) (lf 1044923083607834632) (lf 12886425772) (lf 12886425772)) (node (lf 14564270233) (lf 1153022671085568042) (lf 14564270233) (lf 14564270233)) (lf 8523833459))) (node (node (node (lf 40134926016521) (lf 3522833) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 9298167911833444024360) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 8707908114877520871436) (lf 40136939708425) (lf 40136939708425)) (lf 7315693637)) (node (node (lf 1171471) (lf 3162443) (lf 1171471) (lf 1171471)) (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (node (lf 61028197523471) (lf 140748629737510) (lf 61028197523471) (lf 61028197523471)) (lf 16846250155)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 1044957720103157796) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762089264516544363790356) (lf 1153014974101405732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419363505)) (node (node (lf 156132396138508) (lf 139648178307096) (lf 156132396138508) (lf 156132396138508)) (node (lf 8523341855) (lf 6789194527430081380360) (lf 8523341855) (lf 8523341855)) (node (lf 2056403) (lf 7674674293757002055728) (lf 2056403) (lf 2056403)) (lf 1711436585663037532)))) (node (node (node (node (lf 1106053) (lf 9445881521099734106334) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 94568603549726) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575601) (lf 747685508469276684) (lf 12953575601) (lf 12953575601)) (node (lf 16980353229) (lf 1153035866567475262) (lf 16980353229) (lf 16980353229))) (node (node (lf 110511187435657) (lf 3260709) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121808009) (lf 139649520484396) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 792721505279934484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449927719)) (node (node (lf 13892706439) (lf 3391835) (lf 13892706439) (lf 13892706439)) (node (lf 16040468623) (lf 123159127523406) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412305) (lf 1098975076840013872) (lf 53331750412305) (lf 53331750412305)) (lf 139104396091597)) (node (node (lf 1677910035) (lf 102264245534736) (lf 1677910035) (lf 1677910035)) (node (lf 4362543145) (lf 1004403883784994864) (lf 4362543145) (lf 4362543145)) (node (lf 974871) (lf 1153029267752779812) (lf 974871) (lf 974871)) (lf 16846332147))) (node (node (node (lf 4630683653) (lf 1157564759124345024) (lf 4630683653) (lf 4630683653)) (node (lf 1315106069726691365) (lf 9371810767442782191646) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 9445602264933327044768) (lf 7010501415318493364236) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 123709622460577)) (node (node (lf 11476770955) (lf 3244337) (lf 11476770955) (lf 11476770955)) (node (lf 58827831861259) (lf 1671244) (lf 58827831861259) (lf 58827831861259)) (node (lf 59928820162573) (lf 7010591491709087449108) (lf 59928820162573) (lf 59928820162573)) (lf 13282128667113555558440)) (node (node (lf 79724190736521) (lf 3178857) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176328683662) (lf 950373879711924232) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178595529) (lf 1062953976402378814) (lf 132505178595529) (lf 132505178595529)) (lf 69826438291535)) (node (node (lf 10330573028832560971784) (lf 8855364976076177129488) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819325083) (lf 7674476113383164837896) (lf 12819325083) (lf 12819325083)) (node (lf 1777753) (lf 6567833617236861780010) (lf 1777753) (lf 1777753)) (lf 1135041812513980628))) (node (node (node (lf 2617368583) (lf 3293449) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 1376296) (lf 1384489) (lf 1384489)) (node (lf 1026932878649892996) (lf 1153018271025725452) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1925349)) (node (node (lf 95117487743115) (lf 3473729) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 139653010145376) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 140748495519780) (lf 121509793800333) (lf 121509793800333)) (lf 7449976939)) (node (node (lf 97317584773257) (lf 3277173) (lf 97317584773257) (lf 97317584773257)) (node (lf 16174686381) (lf 116010289201200) (lf 16174686381) (lf 16174686381)) (node (lf 8265082710607389065360) (lf 140753327358060) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 62129856913489)) (node (node (lf 1269787) (lf 94568200896536) (lf 1269787) (lf 1269787)) (node (lf 16912957612) (lf 6125057697579801018376) (lf 16912957612) (lf 16912957612)) (node (lf 680011) (lf 1153029268155433002) (lf 680011) (lf 680011)) (lf 16980598971))) (node (node (node (lf 79791760605864921497911300) (lf 3408153) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 102266124582956) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 720657313769357326) (lf 57729796874249) (lf 57729796874249)) (lf 6778560549)) (node (node (lf 43432789811215) (lf 3457357) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906250925) (lf 9372080998813587701818) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929432590) (lf 855777398426681386) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68726792478765)) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 1378164162030886930) (lf 950352991003951142) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 134705007206549) (lf 8560081973902582349860) (lf 134705007206549) (lf 134705007206549)) (lf 132507057856689)) (node (node (lf 1279072873453092876) (lf 109961363914776) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953575583) (lf 7674647250169005228040) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 1153025970023153712) (lf 2056347) (lf 2056347)) (lf 141304224719085)))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 1204359) (lf 1204359)) (node (lf 123708011454623) (lf 112160789856286) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 828750301762093068) (lf 106115691389089) (lf 106115691389089)) (node (lf 1040479) (lf 1153049061915164752) (lf 1040479) (lf 1040479))) (node (node (lf 7379382255801213173892) (lf 3211559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 1523770) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 936836693356052500) (lf 1663051) (lf 1663051)) (lf 15638257863)) (node (node (lf 9346855575561) (lf 3375457) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819193999) (lf 138552693194836) (lf 12819193999) (lf 12819193999)) (node (lf 62128917192781) (lf 1044932980823097394) (lf 62128917192781) (lf 62128917192781)) (lf 130307497500845)) (node (node (lf 253975) (lf 123154966773776) (lf 253975) (lf 253975)) (node (lf 106115288604825) (lf 140751649767472) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777863) (lf 1153055656032239652) (lf 1777863) (lf 1777863)) (lf 9224480056519836713138))) (node (node (node (lf 11074084997) (lf 3162371) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 116558836432926) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336097181701) (lf 8560036924712169029644) (lf 42336097181701) (lf 42336097181701)) (lf 8302034753247350751392)) (node (node (lf 11476885643) (lf 3227955) (lf 11476885643) (lf 11476885643)) (node (lf 10994736881380184383498) (lf 131955220676686) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 100344827939109294114947084) (lf 747687708834709540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132506789404841)) (node (node (lf 88520417992841) (lf 3178861) (lf 88520417992841) (lf 88520417992841)) (node (lf 62126769446957) (lf 1004407179904008204) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595473) (lf 1044942876427747396) (lf 132505178595473) (lf 132505178595473)) (lf 140203907735783)) (node (node (lf 88520954912905) (lf 123154966773776) (lf 88520954912905) (lf 88520954912905)) (node (lf 16845856947) (lf 720657313366704136) (lf 16845856947) (lf 16845856947)) (node (lf 6510288969) (lf 1153018273038991402) (lf 6510288969) (lf 6510288969)) (lf 8523800679))) (node (node (node (lf 11208302727) (lf 3293453) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 8855355982071061905448) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 7010591487311040937996) (lf 5302198343) (lf 5302198343)) (lf 1990891)) (node (node (lf 112711552868493) (lf 3178821) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 2080894) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 828753601639153702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449960491)) (node (node (lf 6493974569610265067656) (lf 3219847) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16174817457) (lf 17181696160) (lf 16174817457) (lf 16174817457)) (node (lf 696403) (lf 8560036937906308562980) (lf 696403) (lf 696403)) (lf 62129722695729)) (node (node (lf 483355) (lf 109961363914776) (lf 483355) (lf 483355)) (node (lf 35738356244511) (lf 8560027915313891016712) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 1153051258388316202) (lf 1007643) (lf 1007643)) (lf 16846315707))) (node (node (node (lf 84122371432583) (lf 3473693) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 131952938975276) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 792721504877281294) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638241445)) (node (node (lf 9961593089371192508422) (lf 3408207) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130303739076749) (lf 9298077857433082495048) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297806) (lf 1062942981286101034) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129722466349)) (node (node (lf 1677893637) (lf 7822104113566684741648) (lf 1677893637) (lf 1677893637)) (node (lf 133053390676114) (lf 950356289807319082) (lf 133053390676114) (lf 133053390676114)) (node (lf 9003002018649834406036) (lf 7010564478907416199204) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303419314385)) (node (node (lf 10551960982613777399830) (lf 7822347312344609701912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325179) (lf 7674701293364533772296) (lf 17114325179) (lf 17114325179)) (node (lf 8389402717) (lf 1153051258790969392) (lf 8389402717) (lf 8389402717)) (lf 16980549869)))) (node (node (node (node (lf 872488965) (lf 141304358904033) (lf 872488965) (lf 872488965)) (node (lf 123708011454609) (lf 131951999451166) (lf 123708011454609) (lf 123708011454609)) (node (lf 17248559289) (lf 1044923083876270092) (lf 17248559289) (lf 17248559289)) (node (lf 2089183) (lf 1153055660998295662) (lf 2089183) (lf 2089183))) (node (node (lf 7379454317793767399556) (lf 3162411) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 112163608428616) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 1153011674492731412) (lf 15772262603) (lf 15772262603)) (lf 15503777959)) (node (node (lf 26939175837705) (lf 3490145) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040583335) (lf 139653010145376) (lf 16040583335) (lf 16040583335)) (node (lf 53331750363153) (lf 882806692772347960) (lf 53331750363153) (lf 53331750363153)) (lf 8855504637150434525356)) (node (node (lf 10671546515) (lf 139647641436176) (lf 10671546515) (lf 10671546515)) (node (lf 105565532782744) (lf 140752455139384) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023635) (lf 1153018272770555942) (lf 2023635) (lf 2023635)) (lf 1675407238955417700))) (node (node (node (lf 13221601413) (lf 3227907) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284316102788) (lf 139648580960286) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117111747322053) (lf 7010528436916257636364) (lf 117111747322053) (lf 117111747322053)) (lf 843877)) (node (node (lf 1140957195) (lf 3277113) (lf 1140957195) (lf 1140957195)) (node (lf 12550758539) (lf 123159530176596) (lf 12550758539) (lf 12550758539)) (node (lf 130305886871749) (lf 828752502127525924) (lf 130305886871749) (lf 130305886871749)) (lf 132506789159081)) (node (node (lf 114909770817679) (lf 3162479) (lf 114909770817679) (lf 114909770817679)) (node (lf 62126769446929) (lf 950349691261059092) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353741) (lf 1071971071261786192) (lf 132506252353741) (lf 132506252353741)) (lf 17114718443)) (node (node (lf 101715631349897) (lf 86871619387416) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953542829) (lf 765699906710355976) (lf 12953542829) (lf 12953542829)) (node (lf 14564368585) (lf 7010591503803715354666) (lf 14564368585) (lf 14564368585)) (lf 139654554599654))) (node (node (node (lf 13356032135) (lf 3293455) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 113260972589096) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 8707718963693170966540) (lf 13490512007) (lf 13490512007)) (lf 7852597349)) (node (node (lf 7527046280383705464964) (lf 3293509) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686315) (lf 112162668904506) (lf 11879686315) (lf 11879686315)) (node (lf 8707854109071898083468) (lf 1044926383753330726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726059)) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607917) (lf 1004403882979688484) (lf 132504104607917) (lf 132504104607917)) (node (lf 1990867) (lf 6567806592340562624548) (lf 1990867) (lf 1990867)) (lf 141303419363565)) (node (node (lf 12550660251) (lf 123155503644696) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956063) (lf 7674593206973476683784) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 8707664940288851722288) (lf 1810635) (lf 1810635)) (lf 14020088513050675347548))) (node (node (node (lf 110511187370119) (lf 3408159) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402149) (lf 105564659515436) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 140748226936846) (lf 128107132035269) (lf 128107132035269)) (lf 16443547845)) (node (node (lf 9731956871) (lf 3178833) (lf 9731956871) (lf 9731956871)) (node (lf 12819243179) (lf 138551887888456) (lf 12819243179) (lf 12819243179)) (node (lf 44535523156041) (lf 801737501433020464) (lf 44535523156041) (lf 44535523156041)) (lf 110016382146554406048989228)) (node (node (lf 117108257235077) (lf 86871082516496) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825623063) (lf 950367284923760682) (lf 3825623063) (lf 3825623063)) (node (lf 729159) (lf 7674674287159932289060) (lf 729159) (lf 729159)) (lf 9445818464107210014896)) (node (node (lf 105014166282383) (lf 8855446045267516456984) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 8707800026287440527368) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 1153035865762168882) (lf 8389369933) (lf 8389369933)) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p26814 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c5f284cd1da2093c5f482491cfa0df41c18009176a2fc45fb8107052a0c8c5fe8c010ea21b5c15a889f1142228c41c883d108222ac4a088b706861cc41ff87ff07fa0e8c1b7878b04861a046014e9997be3a647684f0d97be3b447868bef1e2a3a663458bfd052a3a6278acf031d1602847868bef1e26228c42088b7114220f44a08897113e20e449788ab17be2f942668ed1049e2fa41248e7d06fa0e0c0048bb517e22fdc083829506462ff460087510dae1cc41a187ff07fe0ff41d1836f0c861aaa789cf0317ca3c462668ec105693c3e45188991cf93c3600c8ecb85ea2ffc7688f0317be2f94266837106ea0e8c1d587890f222fdc60186651d961a2c5fe82951e093c2e36b8c009e1320dc0064f0782320d020accbaf099a3a2c5f48bb502b204644c64f0587022fc2781c2e11e03133453c4eeb8702013c5fb8eeb049120ee41d800c9dff056408c89989dfb19f438e4ef983fe2f12763c2490706013c5fb8317176913367688e8b17d20b14266864f0cfa2ffc16b82cb175e2f9405782c31d8e0eb45f78bf71df22fc413d8ef29df33a2c5f484cd0cfa2ffc1658be50c9e0b1416b8baf015e0b0c7638ef917dd3bae3478eea899b0b14266801d04853be61bd837d17ee0c445ef44cd858a3a2c5f484cd17fe0b5c77c4efb92a224e2266c2c5099a3be65d78ef7807a090a77ac7fb0fda02b24a6c94d12ae24c2778c76b18093b2626884529d7319ac2b2843c899b0b147118bb91d162fa41648be50dbe133460187f704863b2475c82c317de0eb47788bf69de70e0c5ef4ef187a22f1420e8eef86f62fc2266c2c51d162fa41648be50dbe3bbc12144bf899a12fc2f84eef9d162fa41648be5058a00440228eb905862fec5f783a30cd615943c5816306de22cc41c88d7019610f2768ced1058a08f47688e8b17d219f45ff82d71dca2eba776c95511653bae18c8c009dd30c745da4ee780be16b2771c945129d210e3c588dd1086253c3d04ed19da2300c7458be91da62fec3358ee30cee19f45fe8bff0eae3b945d784d9096229cc1708edf17c93b9601e82f304753b7e3698ede9dc73b446018ed317f619ac11e824105c20bcc17a801d00822f945d78bff1772029436984b10aca0ad421e8ee1913e255446b4ed18d023b44170823c9dbb255c4564ed18d0208f45f282f517fe1b4c74586811da20bcc7698baf17f6029425886671db93b7e05284b11dbb1bfc49b8edb9072227c15a4ed9980224f61918bb49093212449e4ed792aa225215bce9d056d3b561798bae9da7011434182409da32ffc5f487470eae389c5fe8ecf8d261b0a766c9370dfd226642088989d973b0c36988a7125b192c424892c9d930b147458be9002202bc1218baf0cfa0b5c5ff4ec785963b161d98be49d871b4c1594ec18da60bd45ff4ebf87022f7a75ec6db0dba17c2759c2c51d163acc5f44ebb80320b0a75cc03d175e00447458be905ae2ffc75bc3b31d3d3ad633e82429d673abc1598baf0da60bdc5ff4eb18fe21ea2757c0a505920ac2756c7910d02090c00983749d1b255c4504e8b9d1609e41758e8917f608f4746823a9d570bf45f24ea987022fda74dc77318093a2e5ef82eb1d162fc474d8bef07023a0c5fb4ea79d3a214a752c0450d06113a751c0451d431a0c2284e9f8dbe0b0a74ec955113d3a6e1758e8b1d330df45f848b5912e255c45a4e9782922f1226fc37d17dd136626f85df09b13a5649d8857922a215a749c8551d23254446d4e8f8f220dda745c28d1d122fec745823d1d1b01045dc803d175e007400986510cb619dc33e868117fa2ffc60184b10aca10f446b88db1072210444f892512723a345f286d3014a0b4415b870107461f741e74e8d8606300436786890c961e2c1ba8bee9d170a3411d4e89808a1a0c11f4e8792a22232374c669005a08d205cc6e901720b0a742c8411252192a741c3ab1d030dc41b980130ca2090a73fc6050b7a18da392c2f90e431c8432787249cfb013c1244e7b92ce21f273cc67b0ff939de4cd89e300ca2a8a73ac04d1ce71a2c124463185520a8433b86c08c5f186c318862f101e17ac27946cb8d9628c2738c61b0b86151c31b46cb941a1a9c51d46c98d9619343644e6f8c3615742de85ac97af09741288bd69cab186c293849d09e9120e30e8e5488f3120c23c85ac8faf1f643eb86589cdb38ec105849583ba006a247c4950b2e123a371c5710cfe114a370c6e30dc217c2735c5c7039139a62e381ca9ccf2464359c95d12051ac6359863f0d6139962fc81e90c4e398e43a8e6192ba246272fc49909693976661828d1a09396e606828d1825396630f85ad101617c272bc61d08b6127429284f49cab116c27c4e538faa204a728c61b0a72181c31a4e4f893a1352726c3971419392e5ed8be704c22faa724c1ad1c8f21f44b3886c9c8b200c721c885124225ba720c1d7074d073637485f0838707342cd81c29c7f0ee405b82c29c7b1a2436b87329c77067c0ed820a9c7319cc36047138e26196238ac61903a238ca383c7070e2a196271bc1df040938d62d3859901261242719c3db1c5538c60e281c7011a0e62717c6130b6217cc3144e2d93c60e4454d4e2b832e07da714c5f50a3212d2713cc0117fe1d345f44e258c2614842dc862c816316e431240ad815a02c42f84e238082090a710c16b06e9) (q (ReplayFast.packedGroup 6 0x56632887930b5a0e742e386c681d72fa40048bd5036603ac1d18eb717ca0b1c0de883d049a0a247418bfd142a1e24760888912aa227c49288ab1d66029c0ac8c009d8300241178bd4942b00245ea82c71c4228545dc8c01005a0c841188bb51112029c4aa889f056120f60048bd50caa1a6c34c8c0117fa198c50a41bd8746016c41e8bb50f2206f46014eb7876603aa50ac00917aa0b1c36b82b3114625444468231005a38845dc483d802e0dd241bc0a7115506f60048bd50cda0b1c05382b102db228c4a8888d045d03ae0b6883d01d505b632a837281d72fa40d9800917aa2cc4126828917fa198c0de8be5058e0dcc1b8878902c205bc0b6816b177200b41168889111625544ab8837113e24944568eb318020c7c1908bf704162ed405388ab001a0f541a080eb180a107c50a4eb38dae1a2432541bd836606f418a831317fa2fa46008751176a0dcc32b82c305ce0b943c08eff175d21064458edd068506f600c837083672fa40048bd5165e2cc4420895511123a2c7418231003a00c4016802917f62ee45d7816b030206240de81b30ada388432887950f2602b42d6801b08be113c26085f1076a0dc2741c00917aa19b460187911d053a2e0048bd5058a0b4c16382d5175e2f945ff80af1d6d3a0e0048bd50cb619a45ff87f70f512a760048bd5003a00c40168bfb177215c40b58188927b3004123c68f0dae091a435c6cf0df921065ef8be900122f544208371153a0e8c762889f112a0acc1588645000e0922420c89f17be2fa40048bd50032004c0b0816d02d62ee40168841127a0dcc32886550cae1e243c98791180619b4119888d111e25444a28939129e3a0c43582c305ce2ffc74587a30fba301420f83ca9d1700245ea866d165e2cc42b1856517f611442298479094a2ff43ab86fe90d7227c5f48be5048e0acc15a868b0d1e029c5fe8c01176a00245ea802d0cda08cc447894510d6222c4ab88ad1d160d0c1ea8f149d1700245ea802d165e2cc43a38c05083e1b041cd847903462fec2b2817a9d0700245ea82c5058e0b0c5f2493d80122f5449e8a9d858e3b1249ec3a305663b12420c00917aa227c44a8bdf17d219141248007009e2ed442083a31d8a22ae16382b0908305b40b7801917d20dcc3ca879310822ffc0048bd50d9a2cc44558be50dae0b1c60082b106462fdc1ea83e107c624f420f841d10220814512493d953a20443f983ca91570b9c16148418da61b3c5f2831b1801190e052800917aa00a45fb88890c860ad415886410da60e8c1d2823117fe2fbc12782ef17d209a41288bfd17be1a64126883d802e0dc2321c8a3108222dc3218bdf11120ab40048bd5005202f45fb88ab17fe0bec3348231049e094c41e48ab9156300c33c838317de1e443d483c306e522d62df85ac915700245ea866d046209441778be88c8722240048bd500522fdc4558bfd0c8622d45f749378ce21b0a45ac69900122f5411a822d0cb619a4336824f17fe300c3c886590e0a1b0a321c8ab17fa1a64444800917aa00a41d28235045a190c32d86690cda19bc127836f17fe300c5fd8163049a2ee400786e30e221b0a455c88900122f5401486630462093c134826d17d220f65f8883988360e62266c05f04990abe02186e282b30c845da40099da23c04004827f17fa09ec5f88f0317ca13341278e8b17d20bd41798bff175e1b4c3ab80a5056a227c41c88ab06860d1420081191dd22fda024c1e303c2006a004c4cd02b20124004811314e10126768824f099a3c0c5f28bdf1d16056414a8bfd0d1601241238839126e24bc5f482f505e62ffc5d787570cba3b7c35686ff17f611942528ea4801300247418f031d1613345f48bf7064a0abc193473387460f1a157c3dd07b629f4507873b020229dc19f898c80933c0c5f286cd0da61b5c5ff8c010cfa012460287f30ebe1c72089c41f180901267818ec117c900265ef8ed102b20a545fe868b1e062f941278bef055e228441e88971cfa0e0c5da8bf7127a2fbc5ef8ed1049e3a2c0ac829517fa1a2c15788a1107a225c1c18bf71cfa2ed412480491282227c41c88ab001213345f4832318021d441a28733022a138477c8112855f2f7c7688159052a2ff43458f0317ca133412782af116a0e8c1d28bf7081a0f1a49ec3231e1522d615982b10c92001c005824909bf22d41b7415997be2fc40ac84de855f3c0c5f28ed51e2505665f88bdf1d5205647414247912a227c1248007056905660ac8f031d162f7c5f284cd1da2093c1238c010dae0abc1248e7d000e2ed415a889f114220e441e88ab128224f41ff8bc505ea0eac0ff8e2707fa1ffc398493d9da23a2c266824f17d20d0c17a8e26855f3c0c5f28c010dae133444b883d11423b5415a42479e062f941238eb3127a0abc786493d9e062f9478882479da205645ef824f114220f444b8e7d127905665f88f0317be2f94322868f180205641be824707022fbc5fb8f0d1146210441f82f31d962ebc0b0816b014a00340138bb89e1b3c0c5f284cd1e193b560528ed49e2b0c8c5fb415997be1a3c6008bf11e2a00f40ac83231d513c567688e8b1e293c3615a80a7127900260048bef1e1a006400882430ca20dd278ac2a91d3319dc12140099e1a02840088f0317ca13340048897107a228415a86d31d6a2ffa004c0a11d323c340088f031d16) (ReplayFast.packedGroup 6 0xa04600868917fa19cc361835707310bfe18882ff18010c460728bf700062fbc1848ef285ff0bfc5ff80e517ee000c5f7800917aa0c444ab88a1062e2f94191c00317de03945fb831985fa3bca18bc3a5059e3b0a188cc0501ca2fdc1888bfd0ce61de418b8bf1070215b45ef43178ef219cc14d86c30caa3ac2188c94105fe2ffc3a487310ffe1fc4211882f069e0f4217fc2ef0fee301421183d085f304cc06d42ed92861cc215bc0e517ee000c1c18bee848f0e645f840e581ca093c0048bd5048e0c145ef825317e210541cc424781ca093c0048bd517d209945f8816d881a0e62072c00917aa03945ef830506220c7c18e8be917ca30045da82c70c82228c4a8888d00bd03960048bd502da2f940728bff059e091a072c16d17ca00245ea80e50746091c1638be906160c345da8c01014e1b5c3478f0f05710396072824782da2f940048bd500be0adc4448bb512aa0c8c49e40e582da2f940018bef00122f5416282c717d20c2c186840f176a300436b868f1cfa225c4ab892701ca300c336878b0c9508be3fb8c0282db000c5f7800917aa0bfc18c8be918021a3c763889512aa222402f82d305aa2ebc5ff83ad10d503963fb83c880bf00245ea822d045e0074018802d005219a43368bfb17722ebc5ff8c0309a21b8a001c00917aa017c5f880e517d20994176816d1112255444a800317be0be45fb824717ca0c5c7758bb4848f0be45fb800317be0bb40b6888912aa017c5f8800917aa03945f48265048e0adc76c42f980062f7c02f8f048007000c5fb82ed02da22244aa889f06220c7c18e864317c9000e176816d1116255c456888912aa227c02f8bf100122f540728be904ca10041a08003175e04645da8321062630045f286d70859000e00182ed81ca3a2c5f4400381ca2fa402f8bf1080200245ea826502da2224445889112aa255c48a889f115a237c1a1834114822f941768bb50642000a176c11505da05b44448955113e2cbc59880a7056a1b4c5ff82f901c2134c53880db003202b454ec79506f129c6176801306e1290617680e5062a389c435c6df015e0ba416140038e8e2fa40048bd5058e300471386d70ea20ad45fe8c050006029434c86710fe62ebc360872508ca12942688bfb0cde10e21bbcedd11150bb676283ab17ee03945f4800917aa0b1c02f8bf108020e8c1328b2f16620edc1da816d1112222c4aa8957113e22b47578ec306822ebc5ff8115129e0be407042b18fee19e4391416d80be2fc40048bd501ca2fa4132886a816f02dc2f840e581ca0bb40b6840f078d05b61d580e5856205b475b8baf05da00245ea8b2f16620ecc1db83b517ca0b3c5ff894f1d2e0386070801101c905b61bb82ed02da017c5f88a71071e29020b6cbf700be2fc40b68ebe90d700245ea822f045a19b454e8c0282db093c4358be505620e8c0048bd5050a2ff4331830918021b5c0b682b290d70ecc158442d814a0ad21bbcbc5085a3012158c2ed05622ffc1bb8c048e031dbc338856d8d320a14361437788461fcc1e642b1856200245ea86690dda0bb402f8bf104a62f7c1838bb510d60bf45f286d3014e0ad44518951111a08d4374801d00622ee45fd816b0e020ddc0c483c7079e1e542b684230ff921ae0048bd5059e3aaa158c86b00122f543348bf700be2fc4117888912aa227c1588be50da60e045ef8307097e2ed2158c05f05622fc2435c00917aa017c5f882cf05622f9241ec67f0f51190e6008bb50c831b5c25f42ed8c822f7c16f8be5060a0bb2320c2df17ca0b1402f8bf100122f5412982ed06162ed415bc04f0c82092431f8645045e0adc25f4641912a225c4aa8957111222841178641097d0bb616282ef05da2ffc3218bae8c5f165c2cc862e8e0305ac74744bf814e0ad222fc6050aed0ac617e82ff1d522f7a02fc45f00122f541588bff00be0b3c762405f80122f5443584bf180619b422f83a300be20f45d780290e0120f602f82ed10d6117c02f800917aa2cbc598883d003a00c40168bfb177238843ca83b508360f440c4860d10a717c405684c101c50ade74e88888563117c15b83b5056112fe3c88374856f0edc22f42b190d6117c1d1805f00122f545978b311d06129425f894f17f62ebc0188eb31d6e0ecc1d5841b05de0dd41e88be50caa195c3c987fb0fe61c3c2f888110562127408a8745019a300442986d7056d3b0648a88de9d6f00245ea82cd1d893ace05280a317ca0c045da4e8380be0bbc7414e9b9dae2222158c00917aa0da4127829b17fa0ac433188a31d0e08c2741c86b00be0dd432886571d361c7a435c45f00122f545978b310032004c0b7886b058a0ecc1db8be5059a0b3c5d78bff142b038c4a7c4c309a617c2435c00917aa05ac5dc802d107b117c1d1805f1d061c061d9870117c91e8e12783988e0300245ea82351112255444f82b305621b5c0538c01061e2ed222fc05f00122f5441e837306e219443c48791002605ac6018bb90cda00b411a888d111e25444a28939129e106c1e383cb05be0bbc3ee8be517fe1e8c36985630aca1c0422f8bfa8c871b4c0528edb0c8520f602f82c508360f1a22fc4a508a506f63a4886a82b3117c00d40eb8aca10ea02fcbe900122f54075825117be093c1348bfd0d32093402e805f002e2cbc598815906e906ce16380a70562228c4a8888d0469))) (q (ReplayFast.packedGroup 6 0x3bce3dd87bd0cb13bc62eb889e9ddf175c44a4eeb8c3615142e1863491a723544694ee992da23ee4a488fa9c5338a42ea81ec9dbf1f344084edd80ca06b276cc33f08153b560bc81aa9c8f18641f38e469da3200c45786289d97152c31d4ec787aa101275fc8291d7d3b1631083f91c6d3b0e40d8ebf8c1218e2312c5b70a3a189275bc0ad003514de29b84f89d67181c29f86348d3b19dc11e42b183d60ac434e4eab8c423aaa723c7c31c8e38aa758c5b70a3e189a755c3eb1c6d3aa64b38965113d22362fc888c9d2f04041144941919223444b3892110fa247c4a081f688bf157422f4e8b911a064449181f7110f23544434e838c0e150431b48bb92a622ea73fc5f90b7222340d58e67923639864a988709c8f390c44a4e278f8620da602c7cb106f0f7441b889e868f0d1c4b24c038c420fd471b424787ea091a600c61f07e608142f7881097ff06541f08bfe9207240c43e4bff8b72184c0ec8a7103ed2ff63e987d10cb12fee01d81810032038a5fbc61f0faa0fe440b45778aba182c2bb4bf18aba15da2b9c43f0ae52fbe338871c97d302f40f64be581ce07b405e815697bf15742b94bb99242247a5dac19503552ebe0eb81ea966307ac597c41510dd0ade0e88191056e07da538ce470355290630f83fb013f1cec40a409d813a003c04f495b90fa259c4a1c8c9080d25062c18628927b1cec40749298f8a1f8a39bc7350e6e1962493c6131c5e245c4b3887d1c55237e30b88de9207259c48b469d8c2e1a7246fc629122e259c34ec87d12ca1a7234fc6030d3d22de0ee80f904051b8e2da85570dc522ce202891f12422342457c9171157259c4b248a18f86227e30b87b907ba200a44ac6170f720f9c401469f87be1a7a446c5b90c512216401883792ca259c46484048f4725744ad471f8c320f5c0ec81f68e03155c2d885691cce38ba37ec95b12ba25a2371c56903561b5e481895d10dd1a7e30b87c30646256c4ae887f12d21a760fb858f100519261fb88108c871f8c31486419cc2256a2b6c7990fc513364908884885b398c0f5441592ba21d21e4c3db0e2a101443e834792ce2322191c7c30fc50c5e0e88715056f07ac159c87d0563259c4394247833638da117c61b1cfd06ce0ee8204822700c411840e58c1610fc2ba400b8d3e1a742d640058d3e1332001c00317de00245ea8b2f166200145f4824700160b1416382d505a62f945ff8baf0dbe21ac0578e3f0776253c02f8bb9005a058c0728113046622244aa88b306de1e2c1588c0282272cc4597800517d200245ea800b05aa2ffc1638be5058a1b7c71f82d3175e21ac1dd894f0cb619b4117872281cb00145f4800917aa002c16a8bff04d22ff41628b31165e0b1c5f286df1c7e0b4c5d7886b0776253c3388ef10e3d017e01d80e28017091c0028be900062fbc0048bd50366045415b8bdf02262ff4134866300be22244aa889f11662494072836f0016058c4558bb917ca0c541898c01176a1a2408c864b175e1b3c057803b17fe0b9c06d40e5800a2fa40048bd502262ff4134805f1116255c456888912aa24fc44f82b717be091c0728bf70c92191c1598be5062a30043a8873107ba0d0a089c0e517ee000c5f78eef056e2f7c144811307310c4615d83d083670c440d980e517ee00145f4840117e20ffc2168bfd064606cc18b8247000a2fa40048bd5114622bc1a2875118020c541908be5106e2ed218bc0e517ee00145f4840117e20ffc3d141b3848e00145f480e517ee000c5f7800917aa06cc5da838317be0c841898c0117ca1b5c15988a112ae22b41a08347049e09a43a383c8836703945fb800317de3bcc0d9831717e21054191c951064510b61448398882b091c0028be900122f5445188af106e0d041a38be5049e09a43a3831507932ff47138699126d0c8e44687a300bd0c5e0028be900122f54132834106ee017a0d9c00517d200245ea81b3115e2544446805f04ca0c5a0d9c247000a2fa40048bd506820d1c127825104d21d1c5ef8bfd0d321b0c32d86710cea389c5fd8315006206cc5f2431782262fc2123c00517d200245ea831704ca2fc4089800917aa00145f48317049e099412343198cea11e43634317800a2fa418b8baf00122f54169805f000a2fa40728bf700062fbc1d28be506220c4c5da8317175e0464051800917aa00a416983151802222c446895712a222b442a8345019a1d1c7138751094a1b7c1738bfd0ce21c7a18bc0e517ee000c5f783a517ca0c441898315074600145f4800917aa21ac17282ff17fe389c366866905aa0c5c445888d12ae254445689390dfa1bfc3ee84a506320d0c1ff83cc86332fa40048bd505ca09945f883cd0632038218bc00517d200245ea80e517ee000c5f783a517ca0e8c4358bff05aa19a417280af06220c4c18b826517e208d400e83c701b60c6620e815c862f00145f4800917aa03945fb800317de0e945f283a310d62ffc16a805e862303945fb80031de62fba17fc0af05ca0b0a002c0e517ee000c5f78005074a0c645f2400580062fbc17f8c030f1600245ea866d06462f9415b8bdf06120c1c1888c01176a029c15c88a312a2223445b892906de001411a864b059e1a245ff870117f90bfe17f80e517ee000c5f78ef306230bf41848f0b17c90bfe0728bf700062fbc17f868707060dec5ef8bf10612) (q (ReplayFast.packedGroup 6 0x25b44034fc38e4e20027e0c03f089d3efe30b81950f72239c4b788009dd313a477488009f7b255c15548f9832203bc0d48e6111f13eee2d582049f7323542394fb7886205cc2ba4fb58b1a06b27d9c8ef10ed3ec60298096928f03bc4a34faf812e3eb600b81809f570fec7d4c7d510213e9e47d88829f4b13c440b4fa38f8620027d0c5d509693e7e01d80da9f3b174c4004f9b9cf622ac777ceef1c55254e2de89529f33077c1054f978032060247cc88111f2251a201c79908053e5625084d69f27115c2754f918cf21c727c7c0ab01c51fbe2b9843f0fdd3e36082815c9f171cf427b4f898bf218a40e88f87922e3e1673d81f49f070acc0fa48af915e18a27c0c6b3123218a27bfc19f00353df63e188029ef717b427d4f799e4e1f8a7bbc0bb00353dd633f844e8f63127427947ab8f6219443d54f738baa13aa7b8c19f02e13dbe1e9820a908b21144864f4d8bfa05e47a64f6d8cea113a7b5c6bf091d3da60ca8ed49ecf180c4944f63815e038a7afc6e505853c3e0228f098d06090a758c49909d139fe2fc8f629ceb12cc2e987e49cdb010c227483f907e0332732c49d09e92f5e39584e8907f20fc42a496788b6122a4aec1730aed255e01a80390ae925560b9857892a7181431a49518f7220024a4c4b309d206bc47549478c2a3d7a4a2c5c11e1d25063098e7e856f186415b493f8c26250249ac6211cd924ae3098e648e0317cc38045378c3a14da492c6131d61044e3378112837b19740de492184b62f5a48ac2631ce907e630c81f88c5b184c31644eb8c2a13aa2b4c5570ad118ae309862a9007185c40141fd8c3207f20fac61903e907ee30c81fa900b185c40248018c2e2002404c617101113be30a84ee89d3185427444ed8c2a13b2485c9211215239e49088e690f3248443c483f92a220fa434c95110d120ee4ab883a91b3255c46c488b92ae222a477c94911dd21964a4886491d3254c474490792ba241a476c95d11d922a64ae88a89213259c48448c192ce2302463c8c7128d244e463893491c3231c4704847922a211a42fc91510bd213e48a884e917f251445f464b92aa192a24dc955093524464aa8f08921f255449f485b92aa216a325c9250c952436495864a8bb324442ec490b92261762484c90d0bb1241e48785d88b2324242c848e9920e1642473c90b0b21126e473849a908f23a424d400d908e003241fc83f00193c5e3e581d91e2d189630986249ecb065c0fbc61903ed3d8e2dc86278c26189a2b9c5bf0c1615ca403c617100d38ce30c8e329d07186c7414ecb904a3b2a791c7cd1e4506ce31081b29e03087c7804ec38c3e3b0a75fc61b1d7d3ae60178eb89ca7187c72947978abe1e5a0b8c56102e118ee30d863a8c73186c31c46378c3618da31ac61b0c6915ee2ae857a8aeb15742ba45798aba15e227ac61d09e918f630d863c89ef187427b44f38c3a13ca27cc61d09f113ee30e84fa902f187c40b480f8c3e203a409c61f10252f560048bd48413188410442038c42080a71bc6211c6d08163108204840f188410348118c3e204240ac61f102914e62e185389ca3170c7284e3b8c4238ea7b0c1990389082e310820a813f187c1e9809e9ebf07d42ea84ea816316e430981ad1cce02c27aec03301291fbe3f784d89eb719543614f21918621fa787c1c7039605f477f48b78c4222da5cac565172921f643e89671e1d14e630d86070a7218da77dc1790c260e4c79048db9df6236a7acc603175d3d5e0e88e469eab2584478c92111e13ace30d8eb29ea707440f54f518f86180c3f146438c26190a324c61f0faa1922446c613111903e607c80fd00353d3e0cd8ec48c53184c3144f4d9662069a7a5c619032207da472c5fd02f22eba201c17317e10d1e1a3840291ab254c472487b91aa21ea775c6091dd53b2e3048eca9e930744715493d90321f3449e4f478f9a0fec7914f458c361824412863892cb259c30b8965100524f630f893c9e87184c446891712ce259479fc7cb0c2e0f8c79f4f418bf2237e3e581d707ca237c2c185811c893cfe3dc88029e7b031c60e4ecb8c3608547654f3b8c42178c1fd82049e73035400d45678aae159a47ac6210c121714108863890e323d44384f378a960882371c1790dc53cd620a88ca9e67115c23a4863835e218a798c21b1ce12116006891510893ca63e78f289e5f17e40e88e8b8c323a2a796c19103553cae047854902b93ca61fb8f229c5718641f38e2a90eb24644ae887503d93c762e3808f02be057405580e3007e00ec24685a9038923d64a98f1c90cf235443341af92ce23d20d3c1af0b06069a775c8251dd5091e30d8211048d3c8e30f8f229e4f175c2e581ea9e4b143c2fc861309323c94431886512ce252447a891d09d615fc31345738aba15ca792c0c70a0a04a2072c55d01c93c8e40c873b10253c860ca8e7e9e3f183c3fe4f1d919a102a76ac5b51da9392e6ce82771c95247e48f892111a2102a19dc33b08153c6e0bc81ea9e331e8c4654f1787ca391630b8e44910b185c4424f15893a17c2789c17d00353c4639d88349da3184c2fb87c31da13c3e43981ec9e1b21e449089609c8b39140fb4edf8c3e207476f4f0b868e101a782c0c703d93c0e0478e689e03186c4158eca9dff020403b801a9187257446148b992ce22e277cc73f1de524164b389050b21) (ReplayFast.packedGroup 6 0x184c12783e707c22b5c54b87d51ca61cfc85588110e4e1d0c56a8ad10f662ae42fb850d0c5202c448b891b004239ec0d781f501e203cc0ba8911109601bc22b88e90b9e13a24a3c5b917fe06ac5388a971cc20f4c1f3891b15ae394c39d874315a20f0455c850d15aa24ae2fb8626897312d45658f7f133612e4296c4fd0a32148428f850f155e2b445518ab90d7e16fc4b344b9896a0e5c0e88acb0bf2266c4f185b9032a3dfc1c68627016224644958e77082a05cc2df80e51e0a2aba25acf7f072e0e3430285bd0972105c2158217043e254c27e89e3144206544cd81d1128e394429684b5155e2ae421880ef0aea07d40b98fc8928f266c51089e3154639dc2dd81ad1c9221b454b8e7b035e38ac4a38ad720062ae225ac1d109fa39442968aaf1572031c3008499096a03bc7c288ea9107220c47d88810c3203bc22b88e90b9e13aa801c7431ca53f2643f80c70c023f222e9c5d309d13f2e10485ed0b5213ea25ccf7f0b7a3afc56a84b91efe16f4302822f0c7220ac4118ad715a2266c3dc87c3210639c4741853510022a8c5578ab912da23ec28a44b99efe16f430286391056208c11784fd1d7e0e5c1c689e315aa2b5c56881950c061ee43e184b90b762a8c29c852d155e2ae406386f3200512e63e18603022a08bc7e58aaf018e12e27e5c9e30a72149c73b8ab9035a1cac43688ab100112e63e189e30b7a181411784fd0de6400c55c852d1cee06b443788ed0f4612e47e587dea007126439584b72006200285bc5bd0c0a42c43c88e21216542d67ab89bea15f19e43d4504b97be42bc5f84795883a412a3c9c3730f2a1e4c40850b38f5219fc2ba50b197e22f7c0b590af80860602856c21301051cfe3068edf0f9a16644098bf10e7e1e9c779501d87ce40747a450ab8e76205440985990f7a17842ba8bf10cfe2ff2041c08301f142a62a98551214f16fc072408386c60fbc080907d040e020c2cd85e3214b00ec01f857481f3424c07c459191f6164207cc0f9092b424c104820703421252041d09320fa04040d0820702ae0774041801aa1473bcc40a50a181f603fc00d4079810601e400d42f7807a0bda77cc8111df2204a84fc6ad1226224a84ec21320f9426e0ef8206a133166c2d48490a12f3a6c12450958636082a768c7b91da1424e0ed819f04093e062f98f80a023404421c50918a92057a7b8c1db1ee11c4e36c8712a11f213c499508d92322232845c4f10aa1422601980dca10f1404842c49909d93dfe20e8f7ea0cf17ac4094f7f883e419a5ebc1a11efd145628a849908ae2f5a833d067158541ce0808206a0cf0e5c833907313c541c63039070a1073c0429a908195a21cac55c507f82f216d40e88a709803208c600507d87de3eee080820898033eec31c85990b3630027ddc5e30bc20fcc7dd907b87e6204283cc3ef041141de39d877ea093181c82445c38b86151c31e50758932241a839c17919391b8e2fe81950dc541c62a0863aa0db1bcc836506f818e18040f6506d8f8a1f922a2c5c30a8a18f2835c111040d415e25185f09c9328844f190571cee39247e6506987e22052833c3970309242e485896091f3115c47c50658fa6205a831c6f90fc941862cd8638a0bf0f84512505d8082416e340824294e306445388f4aa0b3010c22948f980ca23e282bc197032a2702243c48708f616b282ac6970d2a16b2829c6810f59414647684b6a07b40f431342f78cfa0bdc121504f8866159a826c5330c75412e20f8638a09314fc31d50478b8618e27b4cf6913c541160eb860303d9301e6038bb3023e31da821c5210c5541062fc8f52a07f075c0f64e4f8e1e393a81ec965122d062e4819020830b062c0098184a06705e44a04f658bfa40cc71749d19eca21ca006c8e1001927364e88f3f139940ee05a801aa07313c42a94efd8dbe3bf2818c1790bfa40c281bcf59206b398c4465033923210547a95031885a2232817c7750c6940b639d8812a0573e6c48b4f5d80ae3d72814c73b1029409e41083ed204b1cec72950238f720f9c76850218be6189a80fc73909e540767218806a0370fc43a188149ecb39ec7e6496b8b56082a45ece2f11770f840ec89171cf63d92266c8bd117613344b58eeea0331b6432c5017921a40567608438a02703bc0fa501191c2224a807cdf10aca32aa806c67b089d23f640788110e4e0f4c47e84eea01707740848202a01306bc275500783a207da802c4630b593c5e0cb8f16a00723c44b750018f8a242247ec8fd110e07e27e7c8731cf606bc7e781f488c302b406d410f88c2043c72a4e398ce638e47ffc6550f513ff60cb81f49ff7398c3144ff9977218a27fbc78f0f513fd6025800c9fe702ac06d4ff18faa205a7f7c45b09e53de620a87a31ef13fb62e984b69fd72ee43154fe98b3216ac0e24fe78e1e150c3c3444d807e11327f2c67f08a13e067c085689fc7082c7f0c1070216006a7c5c529093a3e2a4a3c457128d393e2948e4e9d9b192c76645378e7a14da7efc9030c4d3f7604681c29fb702340e54fd98b2e16a40e44fd78f723df24a8c72b12a13f5635f854906ca123c15580431fa71a0c2294fd18b56072a48ec8fb12393f3e2c684ea9f9b0f840ec8f649f9710c43cc8bde9f9310540f44fc78b4e13ea495ce7f122e39ec2dc819103a207d408b892a92cf10fc4b34fc591f6)))) (q (q (ReplayFast.packedGroup 6 0x3c16025806e9ddf045c025806a9dbf390c404437786ee3c1a741c7b91e2d37f674d8dfc944f0f9c1f18a268d1f01343474e7388de1ab2715c7510d121ab26fec04f0d1f1a3c12447098e1219626fdc04f1ce507a60e885f903d12976287852114b937762d890209b7f21d43154dbd8d5a36ee489889c973736ec5cd8b8f04d22d7a266c5c50c710e2e0cb83e7099a0e2a6ddcdbb172609b45ae4dbb84ca09cc5b34db98d12198c84f8645805208c231fc63f0c8a1bfa6ccc06f11c221426b4c3ef1ad135de2e2821b1d0535d622b850709d535a610990729abf1b6438d4d4b80aa06c466a496d890a19d401c845091f716dc2838626816705a4059801a89d3143439588fb100216042c58627123a13a247dc96d12de23ec5dc84e90afe189a28ac72b0a2a1ee47e24d458b8202040bf81c4988b17e44598628889f00e433a8485089d2f6e6a58d0d0eae35125e8c60d0c1e114a5e7cbd104d2097413a8bce97a32f44137825717b52f466228bd099ab00d404d4ca3997a335412b8d1698ab1d7449b4c5390ce248a628c20f0409062e2d8818a9877149c31a4bff843a3afa538c681047927ce01e823a92eb3dfc1ce47139dbe167c40e87cd1026187c1e283c113e6314462a871306f629e454b81d70e7e278c4ba899b043e084c5658a210bf23f3415b887f02f2105456181ed0c1a29c416482d31b92358a4bac3391ad11cfe54b81d7041e086410e8a2113362b2c7e680c50e7d1c4e1e28a7918aa31444f98421103a0f043c983c51dbe1ef43dd859f0b561f34409861f18a60e046be82131b7e2ffc4ba80e10c1e02b43894bff8f7a1eec2d58d990642082c0ee871318760b4c16b8d5f1dde36f2389c0e101b600f43898bfe98a7167c3e6861f1946314c6dd80af1ebd328e16382cb1aee3bbc6fe4c5398a636ec16b8dc90ff637f262ace2b18a327cc210841d103a0f043c983c51dbe16ac3e6881314f231446f18d7d083a10846df8ddd152d31464f9841d103a0f043c983c51dbe167c2d585990f9a204c30f8c5118aa0e0c6dc8213041e36fc6fd8d7501c2183c5f28185194639e64f18e0582f22b0a6fdc3a5152d35d661e82d305ae35847778d749b7f1b9471f90949b733b7c40e87cd10260f044f9841d18aa35f66be8a2098ab39e46df8c551b471b9417f4d7d87c22a5a62acc5705a60b5c6be8eef1c0925d616582c912ea3bbc62a4d759b8a0c546d14c519aea36e437282ff1b9231443fd8dfa9ddf1b6433e8ef29bf70b5c6fd4e79858e0b2c1648d7d1c93381417b8c569aeb0b1c16582c91aea37ec17b8c509c5720741e089f308421e4c6f0cdef06f63782714c0ad1f3d1e9e30687a71cf22f7a6eecddd1bc60e946d84e2590de10540f3442d885a18a2700cd7318660b5c6ca4ddf874a33f26e4c0b90dca38fc2f84a718c1a166444082430c9e29c26d7cdc918c337bc16382cb0592362470982f718c101f6043807d003529c630687cd1de61e9c53887fc98ff0b3c64d4c4584c6354a4f9c3c514f220743e688131dbe16ac4f98c4504120c84187873b20fa2b444cd83391a060e0c6694c45878227cc76f85991d7e2b2c40e87cd1026288463f8c451ad31cec5684c7f902631fc2178cd981060e7263fc41b18fe34741be830919b131162d58599188a106c0e381731ad135ee147823a9af317e44e88f529ad3065c2fc81d11ea621cc73d81f718ff0dec1c1830919ad31162178397152e0f8452783331a0530ae6f08d7b05aa38025ffcbff1856377c1638d7898570b2c1678d6897ff36f46d782d51abd2f9605690a501b529ee5ef818894e316645ef867b1de525d64ba8c2b058e31124f9c81d07821e4c68d4975859a0b246b449418cfa08f2296c03b031107c630285bd0c71079e0f385cd03e112d634a87be86b70d6c28c852113e50d6e4bd851712e9020e1cb808313c504262fa862681e30fcc07c40e58bea145c31340838106266c25a8acb111a246c73089190f4623b404185f9083a16e40788f7f072e0e340ca8941035a05cc510852d1cee16fc0728aaf018e29c4218844306b6397c20c8ab9212612540868109003529c62bc85750f32183456a8f67152e107c1df80e11849259e20f8d1086b73094070803f06b6037468880ab023631fa4a3c91911da10542fc8e28810703c4041821314410fae020857a810703c451083eb1efe0fcc0414881808201142ba43eb81e212d45658f7f14422b5c446891711563cfc54b83eb215912e68158628885717dc2fa8ab0882f105c37a86f314e5105e55886f714f506ae828891881e312d4565839713c616e407881ab15a2209c4108ad520462b5a0d5c0f1096a2b2c1cb89e30b7206547bf838d082e266c71289171232246c73d88ab082a398477781ab035a2b5c0b98e77103a16fc0728ad5155e17dc0e88f04882f03c4214842b096a2b2c1cb89e30b7206547bf838d082e18b448b8919123639ec45584151cc23bbc0d68ad700c2207456a85f703a22f940fa441789fa143428e851715722a8c557845b0b7e024421f848c81e303c420b84b906c612d4565839713c616e41c6819503a20f4c7a588811cc206b40308e7b122e39fc27e815f017a1cfe43f84150bf207b2078c39713c607440788f4b1cf6245c1cb89e3096a223456540f1871a3dfc25a8acb072e278c0ca81d1128e05cc25c81150b72) (q (ReplayFast.packedGroup 6 0x1ad635c86b4a31b171c84c81c88d6b1ad432c518b8a4218b2885d10b122d136626e84d9093a154a8c4c5f7064514ae387853b09a90416082852b203f127427b4fef8f8a3ee637a87e49e2b01840e4461d8c3a3c52223c4470ae914de46c89308a4b12742928fee8a531274294901e88b7116c29b48fb8a0e3ee447d4ffb8bf23fec0f44eb78b42067475b51878e8604141955185a0aa1b0a7e8c5991fa115a60bc8568a3072fc42bd85bf1d494606667825119cd45fe0118669046545f602081888fcf010c3f3517b85b2342a7bac5751eea2fc27fccff911a145e61a683c6a27f183c06b8719227d45de020823aa2eb2f34667825519cd18be2e3817f0c5d45ce1ac88190e761c3c2a18782a2e324fc202516f8c1220942a5863aa2db1e6422f516b84b61a3a89ac53d226914de0828536a2d303ec0ae51678cea1b0a8b2c32b22c7016c12651618cf619e45ef515f869a055a21bc437108945768ad91431f6638228adc6030df2450c78687e49ccb14ac73251598f3215e2745c3e11d1540d681a9044a2af194c38e4365811a0d928aac6df1c7d0d961b2815ea2a742840ab51518dda414416882d71b613a2e2fb8e8aa29f1de441a514d8ee61c82790cf210751452e029801aa293150c0af4f35880e3cd40f65147898e11328a2c541045d192e325894aa287180406581ec9d2b033474a86fea28311142bd513f893a14ac26d513d91a6101a89dc6070a7e18da89cc335080d44de06281ec92b70cdc205480f8122057a3efc3db1a5d1ce625991170fbd18be2218957214a2204023453392b607da279c62f0e7214cc2ef85e109e6169c4074fed8de6180c063851b03da21dc43d88ef12c63fb289ac0d702bd44ce2938636a263151c1174fb99f72246a897c49f05821baa896c7ab0bd617847fb84450cf21352895c5f70c5144a61ff83ca907b15d441e8bf09ceb17fc73a51279e1a07b2892cd11179a099c6674fcf81de12647e781eca2470aec17d51218b5626b288fc54b103e18f288ec67b089542461b09090a237116c2988452a0c717fc8315119904a14cc4a94e5f8a0a397a812c81f07ee409222fc5bd08bd18be40f87390a6641343178634a22f10c43cc90aca22b14d411751138ce21b02888c84f00dd161624c81af121216147584fff8c9a3ffa887c00b0499443620b8d42a123023c8484977883e070a033c9c700ce25da885c8ab100d4426240847f05563f4e0228fd2a20f0ccc6fa51058c9e194c3615103808209027c6c5311f1944060208eb4a1ff3a94856478d8f1a1ea432687bea1fb16f422f8f7520413db623f8f6ca1f719f412050f98ce63ffc36150f78c9e195c3d450f581de13aa800d001215d43ce0298094a1e33494877cc9b034a2f22876c5950be143ae33c867b0af5400632886570e35186630c90009fab02447ea50e986ce208421750e78d02090245ac61d08b622d2872c2bb064d438e3418ef6a1c30fb472950df8c8224a2241c52f0905430686090288e0b1c1432c50dd87da3ea286dc6810f51419627b84fb08b615526afcd5f20ca1c6a370c5f10dc21d0c25150d992ae0712515c3dd07aa28aa701cd1d0c66380a7f6ce090fc92ff65fe8d249c13172c7f647e18de61f825fece0d0c66382235bc6b70d762ff2067c0cf01a6006a7b0c5c102fa3d8286bc309060a205a86acc47095a379a869c19902e14346125824c88a7124c246867508a53c460298033013126b61fb86491e223fc203ac51b0a2e140c4d6407380e6000403a500183b24002867c19d00fe0712866c3f52135418610382090bc64182241c73d09051e9e3e688111df216643d350cb8f760dd227cc1050e8613e2864c5350c6e165c2cd84f50bda080a827c5fb209d431e2fc84b8a0db17fc8364a2787ba289a34fc1d10d3d1f9e33f87e69ebb0a0c7ae4c558d26315261dc607187531460cd8c509af700dc6bd50c38336430a810c5bd20412ffe2e28bfe9803085c60045d38e56174c40250c592b607e2861c20f1d5543063de87bb17fa1cdc40948b58aba22d22c4ce7b0c321f1438f81d90b1224224a4c499129142fe106819b039622dc77f50bd905207c285dc3f10e2542e61aa815e992f325c0d28d2089d3126427450ad8b7a18145ef502b87e210ba5e7c1b10b5924865e7902b1242355c1338be0a1574264734509f87ca200c84ac58f03ed420e35f877ea0fb41cc6e282d51b6141ce16382cf1bd541466238c5b059630f2815cbcf17d635bc12a8d9ca04717cc43a8ddc847f0a4411f418b831607da810c6050ae91f9e2b884508fc31f842e587e6a00717147614ffd922e39ec7fe49038c56240c0fc4fc9a05618aa7e2c5cb0bae3a2a764c03f0cf63b227cfc31f05510e2e3dc838a9f0b1bac32c4f5d828a3d727a9c05701293d2e5a48b51058e2d3211fc677007a08fa5c6cb8d059a2cea78bc26905a6290a434c86911452e3e0ec8f4a965b19dc14b8037047d0a2e1458b2c96e712c4540469b864a1a6c3a24b718d3609325afc76b126d092e125801a96bb1a641264b5996b22e3c5ae825316e12d665af8b5904ca2dca5afc25904a22d7a596c69900ae0932594c6d305692c9e5938b71165a09545ae4b279652094412d8b2696532ca41338b5897271b3c37f4b7589ca38f25b3cb9316ce2d641348b7496cf09741288b6697272d745c9825716e1) (ReplayFast.packedGroup 6 0x66c0c681e903fa090451441fd8f8a184c0eb81fd146628d451b906d0932155c485424195ca16c47c441fd8f8a184c0ec81fd10fe39ec48b86271bba15f45819075161907a658a8ae916222c1c51d85571bba126430c891681e3086404785c71e060714078800f0082010c0f4841f011e08648ba8a4e83d300141268699092103c684e80f08357107c6a740f18482193410c8f03011e171c0e281ef0312005c12680f106ba44d40b981ab01ce05740ab84fd017a465c72682f3124106ae2fc808f0b8e446c10c81c502e63c0c0d581e903a202f40af84fd1ffa18aa0d5c5c7146628d47268a37093214044908ddd21f2245c22a900881e3086404785c7038a0904328864f0c9a0d7489a81ef223605cc31186770d7219c40c48017003215840b4824d09460af4274847b077e0f140af80bd0946188c30885f10fb603c42fc8443162e2c0c58681ab162913a62e381c502d2158431185ad096a0f143088a4f1cb245d215ec61f164e1d141e2882d17322e945d1874d14d1090610c808f0b8e07140f7835d226a416412082bd08ba124434c81890ac241545938a4e857b08647818241011e0d7489a85c7038a07bc88d8189002e00642b08169049a0f14206841f21260af42a484530b4e40a45278ad714420f9c6c442bd8432023c1ae913503de188c308824d0b8e071482c86c30dba248424885a70b4617e438d80bd02ae0bec15e831b094620542f887c114d2296452f84e914d91c6e3118e708dbb1b0c38d84910dba1b6c2d185f091e7357c41644438b623fec51041ef878a07ba0f4c19703a23e0c0f441ef811e08647b08443019e433c069819d02e602f41ae9135213a3e34850815d1e5613f42a38b05146628f451a8a3b0bfe126437984b711e623bc43d895f03de175c3f24b05817a46ec58e8b0f160a2c6c0e8860309321bcc25b8fb303dd46ee05e91978bf207a420a89190c5539c65358a5914be29a453285ff0355110e10c808f1ec20d7484881571ce2465c1cb8443214143e676982410cee1242221c08f0b8e110c6a2817f0af243e484c5197811e08641ae81571ec2070c0bf90a0a2db45b457385f7120545b60fe887f082a4104565490383a2240a738c08f04320d740ab8f610c1a18bc85041ab8932140437981ab0c55384610a8e709bdf14640648dab8bea314e62981288adb15b422f4da5a37646f26c4c41b1b1125de7318f58874b347467683a51a250cf60cd820f07e608142f18dab18022b2c3898ad50bde073c073909d1f8a266c5688977067a3694527497795a2266c56185b10a42465c81189191246031420a886714f23d64095834b02e601844bb8d109b4b020c107819b040a17bc84980b31fc23f141a885990b8e021c40b83210e8218c2059c1cb038e014c01a80b29b1337bc6d2825d04b609447088bf910aa362286ccd03070633fa859cfdd011a388c1504e958ac215740c44e1787de10ba3a7ce171bea1d3c6f94e178ea61d4470b4dab8336083c743907907de06cc74a8daaa0f3066c10790789d2b005c7f04e878b8205fc86c4dab8b82430c00d81db02fa434c5f8879106e536a60cd909c83fb07640cb83e103f9369e32e868b08de1d543564d598cc2245421c88d9112d2be614c81bf0129163628785c888eb160c2c684748dcf1b9c16149658a1e2be2299c7c307be074429984070b1e2592276c1af115613b2641c603082a1e8c7ac8c831251321643989591eb23d9c641c17322d932062e0860b216615da49cc82303e100ae3338c83053e00ac42ac0370cee0902015c667096200ac42a86cf0dfe24e449d8e8710ae033405182351901215633384b10056321442a88591d0e212411a86ff0d9e3562642cda9190a00ac25880a30199320e6d58c831b4e1b3c051802b09623a526c0cd6b1b0209746aa51bd997632fc1398cc6a37746ec13482651a4546ee684826d1a0146e66668c890aca330a802c00b200946de1ff8e2c87131ee41c44f9d8336083c73445f58bea14643154cd982d206023d7c55d0abe1eba277ccd9073513b627784ed0b163e728dac103219208542ef85e309ea16a410151b38ce21b1a87ac82121e946c60cd8211041146be00f865d096246b623684389a5734ac2118d00a3570f7478588a0a3530f6c0cb81d10a65469e0ed90bea34b0cfc48f9042a34717e431451a182f20ada2e4c5f70c5507ee28781fb122e17228cfc9190f46463e2fb8fee92eb25d41cd4a2b87b628aa864c21521913f161f88fc4a09f16cc8274f11825e3c42867c5c7219d2f962ae8be49107142c4414af98a42147c57c50f587e23f1439d835720521f4c3c1870b1de53f1e7e38814a1bf17dc86f912a9f8711542c58fc309f5427e0ec88ab1cf61f2c84f4fa787be1cac8cd462d832e463a2e4c0ef0a1e467c31685cd0b9215fc0fc8fa721e944f689e8922a33f143c31581fb122d46761fb8ff092cb2594464519b9cf622ac40288070bae42524c2c98500ca29528ccc6771c45465e717862d162a14844da5141a0b6450412151958f861f928c9d0a7160146463a181048c97192c3cf45d3900e162c2e9502d857e02ea2f9c5f70be62c5a7b9c0631ee53f16410902c9c8b16e40c883e70f7212e47e285cd1c89463e3dc8e449fd73fac4b74f73872606b2486c79b0f3a24320fdc1af1cf603bc0fd81f90b1a3dca704c5171c11))) (q (q (ReplayFast.packedGroup 6 0x42143668eb51a1a00dc5d4804518360b1483f867d1c4630242b2836b136a0ce40928c1d11322b021b5c7990cfa004c1f585e10bc61fec1e883cf0e46195c1b5837518290dae1b583e907793ad675a8c11058e303275ac2d3059232e2686c2c51d6a41fa44cc77118491b36842907f058a33a460982cd1976424436680451d691b3616282cd197619f43fd872321ee1b6468686cd1a1e34141668cbb058a19f47118c8f0ff6009c0528eb5006e2f04335867d1c46323c4a083cf049e0e8c15c88a311323a4434780eb19a611b413f8d08a21314dc358509198260b3465d867d058a424487cc7f70f52433e32b8722a1230b1433e8e23191e3ad468783eb008a34142b280c51369421616280e0a0ff0b1483a80e120d52a761db8a9ca0eb41d416b82d119d141d667b82c91a1541ae6098c210596304223ac8cd11aa398423a8158926b3f8449a50679d1215e2831c859039136fe2fc81d7018a36fa1f5c04507d541662118d02a0ab08a4112819b1f3140a61ed839120fd250e1ef909f128513b62768ddca03f17e406283351e29159e0bc8566a013442c4464ffd820203e4852895702ad3d567aa87e49ff7450c2eb90628ad317f42b44fc7a0ce3f1a7eac0bf1222235c21e4fcf8066025c00a80dc9ea305cc0f34ebf842e3afa72fc601018e397a786cf0d1ea13ee60f5880390e610544558919100616043144fb383360fd47cc458f83a20f7c0f688731cf622ac803858f1ef93e7689383229e2b314c315412b881604ac1c68f1493db066c10889ec9f2b074406385051f9d3e363a188129f0f15943f14f85811a07227c1c10121993dd67ba90a7063a33627bac5ed0bc614f422080d509ad3cee2208085091902ce0cd80b29e5719dc8c24ee18d02440a23ec5ad08fa072a330c66123593b7614d86c49d6f09246dd86aa9d2f182c21f84d49ce30fec08888170bd617bc27d85a90415396640d87a69c9b024c73440b781721b7c05b82c2916722cc4464e418aa215cc2a94e1d9826045c5e04dfd91c221440364d899b1232ea6aec2d11ab9377e32691569b1333a41668c128e4b132c39246e183323ada34ac61f101a1b8223cc69508f21b226afcf49018a21f268dc2910d392ed61f68712974b08347a74ba38bf20c5a5c9c28916b92d46010865f08da159421d8b4f8a6e1aba02ec28d00b92c5e1758d7a962b19a416c86448b1706bc4558eb10b162002586c60722652c163018fb88a8b20ac2a246418dfa41b2084c64102112b963e28e4094bf245c45588a0946f230c4b4880285db3a1417649ed9e76133241bc7c3106d269e08889858a4e407a059c2110b8a02cc8d8496b8f9620da059c0b30409257e15682fa89db13b448b4837872220da49bc96b102d23ee1ef919b128523ce385865891b716dc22b88fa90b3255c7ba4839840a3a5c105471ba1d615ec5f884d10b7e3f0236ec55f0bca179c7c2406780ce26140348063134d019e03389ec8c7b19d4228462f895611ac21c44bf8b8a18f2251c74b09ca148a242c59b00090c660a680e0805700ac251883880bb0bac11e4005800a093402e85ac8057334c01584a3191e1a645a88b4f000a09341ce805d219e16b418c86c70b8234143398d0f06c31594561402b80560a2c25185990b5607141cf841b12cd00ae2518c8b19a600ac1b08bbd00421a5436e8ce10b4e166436486c308ca196c33b86750ce632dc66d848d19ca159421d8ec111221ba416282d9181e053420d83688057128c34a8cd30dba3384645848519b600ac1878763060631cc36486c319a2122433b86730da6337465b8ce509560b3c75c8ee1097d00ae2518cd30d2a121466d802f00561b74670866719c61c6c42c86c90d860da42448673058a337467284ab1d72236c317485999a60d863bc8ce680571a542428cdb0dba33843518115027205140a98c73181e337405184ad10b21d1c3b1836100562cb416c8cb690b3199c36486c308ca19dc21c8cb711c20b6442c80cc8e3710a467346dd8ede24da251c29b0512334a242c48509451af66fe823282db0a7c0b646b9802a004404c467f802a004404a462f8e962e4a0bdc16302f51866336802d046517ce33182328b4734cc2078d108a630e445da44e9842a170a251c6750d8d11ee10d84cc82b316ec76e407f8b8e056400d807f091911761f7906a88ab0f9c28a444387e61c4a09dc19b039642fc09d81db0405087610e84cc86bb14d48da40fd833a083407e8202863b023c2e3860b087e429c29e862f091a05f40ac80d11f290af66998ddf1a35090612a82671b3d08de22e849083df19fc7e041e98ea21d5c70e40f1801e005c0c490ce81a703c420f821901a6170c56541e582d20792078c0d30432023c1ae8e6903863e740cc819d02e6033c0ab815f09fa151c1df80e7078a28e458e8ae707c245b2069c1ef0432023c0788f7f1cd2070c0cc81e901a606220f4c0f10432023c1ae913503de3dfc0e18fd51cd206647e8862302ae057c88490990d7a0f140f482a1063a0c4c21788f305f507a611b818881e307bc10c808f06ba44d4078818d033606640ce80cf2122055c0af80e709fa14c42fc81e9048228ec5198a35146e16c43138917035e421439590bb147d09060af84fd02ae039c0fe41e9831a066c07385f303d207f451e41e98be60efc0f441fd83a23e1c31541e981ce) (ReplayFast.packedGroup 6 0x10c41628571008203243578c110faf24c4330c8d90875186626781ef19720b1430c8d1b19e918660f78cb9058a45dc1978bbf03de32e41628e8919e211b464689f3182212c411d8a7119f615945508a9f0c160faa2b8cc8d177e33b40e181a513ad133e0f78cb90dda0b1483a906b007a08ec16281ef19721bb483a906b007a33a482d8cfb0cca0cbc5df824f099e388c33b868319ea33c42368757221210ee012846d087619842b184a50312006402f44cf858a07bc65c86ed20ea41ac01e832f177e32342308cf11d4a3a84267914088c3008412782c503de32e4376907520d600f4674905b19f619942308ec111c224cc42884c119da0694885846d19ea15ae33b8ef68983093c13d829519a233d4345846d0eae1ab2230c021058a07bc65c86ed20ea41ac01e905b19f61994075846d1d3233d2197c1ef19721bb41628037165a33d432e832f20ea33a4835875708c2093c13e8cd10d161aac4978ed71cfa31d4251c12f1fe51186162844d806e08ea197c1ef19720b146bd42af8d72036a0f7c2d5059e33a40f78bbf055e106c14c839882db01540da809480571d8c015824502da0cba1cfc4a508710dae3f587f908c10abe115884d0dda19a416782d519d20b6460881ef177e0abc1cf814500662d345aa82c501c2036c22684cf015a0dac3f48cfc889b0b3c16c8c11058a0b5467481ef177e0514070803301b6128437684d50c1e0daa1cfcc7f028a00cc5a68b5504560b141cf8d4d01c2036c25284c7099200640568ac10aca3ae44218a9d19d50e7e0a28033169a2d5416280e101b6132405687eb07a20f3c20783b719de0dec67542af85aa0b3c67482d9182207bc5df814500662d343768b55058a038406d80190312060430585c1015a0abc2638bdf0fd60dae1e8842319f90abe16782d9182207bc5df8033058a0b5467481450dda036c0708ff318ea12843348cf31d2e1ae4127829d0506343466887550d16013c75b41ef859e0b6460882d519d219a4376822b058a008c1578ac106d6213413581ef191a1134679839f0c5d113601d814d01c2036c25280190312158c21e839f9d822244119436b85aa0b3c67486ed083608ac1578ac105b23044162836b05360e7c1b4844d029a11ac679444d804619a41b48115026605342268c7519e6095431784ab19a23a441848901094633e21cfc77919f90dae376822b055e2b0401182cf05b2304416a8ce90cd23434137846d073e113426084a506d51306236826f004619a48848438889b0454099814d18ea33cc0258d990c5d0e7e376822b055e2b0423682d5059e33a420d802305b2304416287470dee1d54679814d06d20a046ac8cd0855f0b143768b5505aa0b3c16c8c11098211340d18ce9055e31fc0d28ced083615ac6a6861911123b5c1cf829b0502343448a8cd08ad715ac1e842af858a1bb45aa82d5059e0b6460884c1089a00fc011806119d22d343348233111e3b8c2b882af19f515c60d181850302158c0b58ceb0f161e82260c03f00c233a45a6824f04de09ac12a8bc919ea33b4668867508361a641e883c7055e1f5c5e887fd0ef21b0a157c03f055e15c43f384cf098206240c2819902d239a42f8841b0fd60f42226c2cf05b2304416a8ce90cd200fc01182c5089a08ca5e4c26f04d6095467a802b19d91136448884f089a01ac08a803f01c23fcc2638c75023a33ca226c04b18ea0be605582f883df08ac426826b22fe22444278ec102e601840e181a5005a0b3c16c8c1105aa33a433486ed058a07bc6a68bc91a7200fc226910b80e201cc02581151fe631d2226c2cf05b2304437682c50cd20b54674802d034a09ac8bf888f11223b046a68bc91a7200fc4e1884f1dc605cc232844d098e33cc2378cf5050a18f4668845f009a277c28f806a889b0b3c16c8c110cd2276422686f90ac61e925e4c62f1d7233cc153c4a5063107be42681a504d605cc03081c3138645fc448884f1d8200b416782d918220b5467486690dda0a9c67a8673050a3344026807100d607bc560862f19e61dec4f086f513ca15ae3f88cfc83df11940f7803f08a2133c263856b0c6e33cc28f89de854f05cc03081c3138600b435182a717921194236846f1a7233cc26381ee979301c4025830718e92b0669c8cc2909b32fc1678cec90971fc46674681858a29c482e868120b63bdc127801d008a00dc42690751792346c13c828d221633dc64d8ac121e23384052804d00e2212c48881631d5a3462885c2d1191a33c467a8ced19a211b48d781a5009a305e470885100e1213612782c5181241ac6108c1b1752346c13c828d0cce307c6078c1708da1a2c02681a500e2213442890f791b2244c21c86f70d59353667d82cf1a992d565a582cf16a934e669c82cf19e131fe63f8c8c9a1b33d41678d4286d734341b582c522160b3c16280e1184243dc612511b853206e41d0510b81c230425e4cbc905a22efa87bc7f32299423e357908f00e103261628e230cb619f406450919b761aba842ced7122903261628d1b003e010411d824f04f22d3c1688d431a722b04670868b009a1abc498893311b2213c21c80c900dd2d3e67b8cf519e233448d7846d0d162d3a686c0c511312b066a1846d1a710dae84286cd1d6a343401b836b05922efc08f8899819626aa1b5d0850d9a3ad483f867d058a0dac87c8c2286d7)) (q (ReplayFast.packedGroup 6 0x97c0368cc508d6305c317406d991206945a48b47058a05341be8cbd00da46e40b189dc80db19cc0708791097a13243d487eb06d617c400983b51d1d00360f7829d01920b4460682cb19760284162803b05f231c4025800d1692009433384310da611840d181890ac617040b088d711c23a7442882a70c1a2f7c3f58be5022a0534036846b19890a9e63880a7065e0f3a0b0c0250cce18bc21e82a71989003601286670032058406d8133029a31c466280a7009600343174461807600940c28bfb0302158c252801902c210f406d88e1026631c40538ff4853b028401780c905a20b2c162829d1a12307c69184611c461944772827919be38841be8d1688c3348c0308c990877070c0d289e2853b032416886ed058a0a7468d906a853b0b142b540a1805e032416882cb058a028414e8bc1175208fc5e3429d858a2cb458b8d08814307bc5dd81ef005e331c16280c9059632ec1688c0d053a051405080df848a0da2050c02f03de331c06482cb197602663bc8cce8057028465d8c0d1776331c20d8299028a0da4260841b223600aa017c43101920b4436982cb03de0b14017846508da11a404c80de81430284772823b006e2ea2050c28d05262f0204cc43b168e2d2465d8c0d1776331404c803b01c2036c7f984c9002a006405086b918e2025c1278619009e06ec3458249112e3a3415c83a314f60dac1e7443b8082417421d8c131782341c0a380e101b6132400a8019012e06240dd8bde887741740208b1717522f1404c839f81c2036c2648019031206040d8c5c117bd037e017846d01920b2c0f780df19122edc58b8c8e81bf07bc06482d101be00bc2368469059610c416281b1005e11a40f78cc501920b2c65d843110961eac667902108460c663be8834836332ec6068099237206c206fc02f08d211b4333843101920b4416586ed058a1a0406f85650632304c5e08d071dca051c127827d20fe334c252868b1d7223747608ee312661e9437a86aa86332c5c5d4809903632b0c0b1c57b0c16038206fcd0f162e2f2a04cc145029a2f12017c0c905a20b2c0f780df005e32ec7728c12805f037c0178ee50192037c017866705a21bb4162868104762c5c11e8c23001e01045d4864d181203ac46b8ed7122a0934607402f81920b440f782c5181a058c65b802f01320c1c6388309199606c42558319198906c6333839f087102660128bbb028a0382017c1ef01be03241688c0d02c632dc1838c7116922d1c33384a50612332c1cf8439003a00940178bbb1912051402b8f5d013206c42e3910e873f1a243a486d311ae3b04487893b0e6238f437d8ccf0ffe13943ee8423105e1df4662432f87460ae2122c423199d058e0f781631776098c21d4163865e1a2c0f780c905a2303406f86a30cce1b4c162814500660e7c65f84c118e2038406d84a50cfe058c0dc8c8882c7013c0538245202e10e43c488d71dae244473e816102c60dd4651439f85a23034019868b058a09842b88e7d1fe631c2197c68b03de03241688c0d01be199c162801d004a00bc5dd8c89028a036c7f9867f18e206e44268261065d037e33380c905a207bc162824f01be0074012839f0c321a2c2308c0d177605147f9832f18e111861cf86190d16093c33382d105960a3c1978460873f093c33382d1059632ec5e0827d0946334c345832fa12239f206fc0c905a20b2c0f782c501be191c345839f1976304c669803d04f609f482d8d0117820cbc687439f81be1a2c32380c905a207bc1628619073e0a3413c8cd7181e00f482d832f19c90e7e0f780df0d161a2433040df849e199c06482d1059607bc16286cd01be32ec60984a3007a118482d8d0f16a21abc3eb8c8e81bf1b34267824f0cce032416882c50fce09e46078c730d5e00f405581331262037c46c839e8fcf07bc36684cf18e21bde1838cb68d9b093c2b8866701920b440f782c51cfa1bdc498893311b2213c21c84a50d9a1864025806f022a1f9c13c80e118191f9e0708c0e8d9b093c06482cb03de32ec66986cd04fa04547828bc08def093c33386ae8cc332dc1848cca8c3318645de827917751866141828f196d15c6333889721ee2272267c24f0876032416882cb03de0b1423084a3051e303463884c1806605147f944a3858a32ec6098c77006e128a230c2c517762f045d48bb3007a0be221dc68b08da00943338d59122a1bdc6de432f8cce009413b832f08721be437b879f129a1ac2197c8dd1d823b8c499879f0dea1ac2064c43b19da0cbc6788667019207bc65c86ed058a1a042b88293051a0a545df907519d233d4230906b099e13022b8ccfb04763b9411e800f008200dc608864d0cee32345df84b119ea15942b88263049a33422b8ca470ae6292221dc32f019207bc65c82c5071a10ec11d823d008200dc33b8c8d177e42ac67a8277034a270a21dc24f065e33c433380c908ca07bc65c86ed058a10ec3408d1b162e09e467d8cf5177e33443458b4f0d5e2d4460884cf9262323401e8660887707bc65c832f19e2199c0648465049e1bb4162907519d241ac01e905b19f63bdc33b8cf50eae1ac449888d901d6323421d8bbf0122024c83f8573030903ae01780ea865f07bc0228cb8819307bc65c80c919e2011602282c51e11032626781ef197218641488cf504f23344345832f0cba0a341278bbf08da) (ReplayFast.packedGroup 6 0x31cc08c80a303e61ba4444889110b6000407a84b10096336c5de80390929191642082df05ce0b8417282c519160c6c64783ff1812326c6448c6f06ef19a412883770c8908b6016822c90830b7c17383bf05c20b94162844f07de424c4208d030702259c6804841908234c46a8841f0702349a420c3ff149209445238c0919362c543a68840949333041c183711979291e128802d045a222c45683430e9a0dc469783831a31113e1ff8ce319a6322c6078cb719c21ba4367874d0cd2224c4458849115a1bfc1a184a5096209a41338cdb19be113c5de4a2f9aa235043a58d4e944f19447ad49038bf2240a4a6cec50b562fda49bc7431ce124c683687f890170fec3a181111f8e39c44058936907f1d0c0cd83fb022239c410585a71ef503ce05180f3107d24be10d85c5223d24460c4801b033a251247cc50b11f11cc6304863b0e621714110490b9c3e242c70a490f82f23e02485c56519692406287901e85730e5c15c45c3843e170a0fcc1d103f123861f387b91dbe3d22438c39110e214c246ec08f1cd523660478490918f415486648b38a1e17dc52f862a913b1a9c799454b872240ca064c5b9019112fe415854b097d21f62fc8f1a90c305cc3cc88608dfb1bf43f2487587e6314242ec20d03362172431c3d51e6921863018f5910f6258c494485d87f63eea2b5c7c50c2a12642b5485587f604041954437842a451221ac54b042a08ba076d02120ba42b2074c0e901da10d421b48539c1e382c1bd8dfe90a3075c2fc8e7f018a21d23ebc7d71ada358c1648c2e909b3fac79f484b9fbe401a421c35520551ff61f78c508ff31f1430190451eb21f9401380a5019a3a9c59447eb8fca0db405282d10da619943d0c7a11db6252a3f4c1d116623cb23f3c1790a610a5e14b88548faf1f5c16982cd1b651f5e62482c7187d1ea66168c3d059e316a313cc530c4d1e968378b0a8f1328fc585816116251d768528ff28eab18345ef47358c0e18d2399c3c1077e1c82382c70d0e091cc630486348003215c42f80cd000203d238fc65f08da03aa37dc4c701b91bde2908dbe8dd704645d446e18b6240f2192c21302023e0c6b48355064a0cb40ee8f5e89db143439584ec8d9b08547c146af87220f22354c3f71cb11a060888f8a8cff2094759464b84a637a22b4c5690ace19ac32544eb8f9613aa330c3f903be448441c4655872222ca279c81f09e5191e2a5822e88c311842fa4619818e17d473181e68ba7066c1068c028b0718a42c1871e8ae322ac0d7872b0a22174a2b5c90b20d913ae785880489cb3a6c48a44cf8c0e0872264c53502d912f6440905a8947180406381d110fa38ca23ccee720090ace1c886e283ef074482082b303ed1186731906e851f3d24147887e839b07341de443d8c1e393a21dc3e9085d0ec666f826d196d00265968008875f2f9c5ee825117a50e861ab8e16873f00d47d7436b87220cbe0ca82f991ca2cbc76a42b984323f6a157c7350dd50a9e6d082691b350a7610c90e8851f10548374187806a061a142c5b9032a3dca122c209040e16ac2f7907a847f066c83c8e871fc107be32a86c682db086c25f41638bfa46820b0c6011f2904ce0f88f3712a5037e43184ea8193399c29840a78ce21d7438e409987560dca015c3af0762253a012c47f1db9003616281ef01920b2c0158cbb001a0092017c4c71ed9009612283d0801b07bc064802b059632ec12281ef01920b440158c0d001a330c012884d058a2d245a383c70f9e00bc04c87f5199d026601f8852805f0ed41d7802e80db19d47e0402f997a0dec660402b804a003406482d1059601146828c1b005634d468f82c5029a00bc64a8b1708762f0a017c03d20b60e7a015c2d118363b9416282d118360b2c682823f1a6e093c14782791786336c04c8da6804b003406482d1059607bc16280250056306c72d8e8880573bdc77286831cb900960128cbb181a330c017802b198a131c070402b805e00fc5a48b4700562eec14c816d00da32dc02b8f5d01430704887406d8532106c2608369007e05b43aa865d0da601b449780a108ca0aba050c68b0d5101b663880a71d3a243c15c806d16ea332a036c3a30e760c346608209144e0f841ea8a2e80571d5432e846f005631c40368307196e02841878cca81431a243568099a10a24ba036c2630ded00ae03080e7014e012c08e802a805f197408a8145026605345dd8c71198a029c0258755005700ac66584e51c7a01b407b402b977631c4237802b061232da015c68b04c61ab46dd8e7c804b00ac0128c0d198e00bc661406d918e2182017ccbb08360a6c369802f01320da2017ccbb08360a6c0368cc516922d1c08a813318e2029c025802f0ec6332c27280f710ba3a3406f402f805e0a6c20d8675007e0f1c1e887cf17a21b0c3708478805f0a6c20d83a0804b058468290e31825003606482d1059607bc162802f014200340128161182615ac6844161851a346c7728c1e804b009433386d319763034663841b053601b4662862f11ae3a7404c8369026631c405380df8e660ae2036c77b029a0da2006c0a100c200bc06482d1059607bc162829d197630344268cc7001a32240e181a500da32dc142830718e20584662877b029a037a0b0c04b004a199c235862f023a37f2036cc89034a0b4460682cb197600943338431009a))))) (q (q (q (ReplayFast.packedGroup 6 0x1574317485ba10a2dba413c1bf16951ebe2ae88270f5e2e22413cb7714f20b4c16a8b33170a01cc5bd8827083a2d2a413c8270fba0f42413c55d1d922dfc3988b410aca209c562484b8abe19c480c46ab82aa2d2a200c6ad0efa0e562378b80863f00cc2ce8593013602540a3848a85171194236846f16fe451c5c042838096046c037426b86422e1a039c55d04d62d04702807316560de45b7828b04d6278c1418b7704ca01cc5958b41005a0de45b78b830cc617cc4478893117e244c425808d072a266c200833f16fa1aac344831f170d212e1418b7704ca293a141c07316560de45b7828305162e0c420c26d149d1ebe17787aa80e709ac5a0838d0b42164c03081a50392278a017c55d007e18f401784651702049403942ef8fe22e2a135c55d0ac21cc459980290312061401a804303462cac5bf826b0cde08cc448884f0b0a2cf41778b7f16660de45b7822b0bca17745c284dd05b212c4539830705f50bbe2ae818503460e342d085930ac2062401a81cb165609ac0218b7f0cde1cc4599802904661ebc448884f10ae0bbc1e888278fe62e2a3d7c42517150bbe2c28b3d0aba0b141778b77023e01ac039800708d603345c084330f5d1cc601d8e948c971fdc32543ab82862d2a1bcc73106fa2de42af856107560de23d7c13f1369045e08b811f167a0c2c5bb401d803a1eb6011802d16562d040c1c18316951cc61c08b7c836f00cc2b080ab2295060e2ae8561036e060a374c59321d903de44d885f01ed1b9e8a8905105923712372d1511bd51b0636082d305ae0b246b246c18d8230c41638c408d830b2c16a8c268ccf3a947708bde8c9719e43d746458e620892317c6730f5904862938224803f007c090806e8c1f3ad46c444858b5612120fec5f903f9044e01881128b0b007c77745678b62243a295c603232912562dd88f8855f1f4c15744898b6a159a227c6670c5d111e0a78af885c70b8c77e40a78db2029a075c66b01d5103e08190c885cf0b9c8aa43af8c2a16121c9c60b22810d6e307852a854b0a8c0df82a4864b127472b860f0e1e10f426d8441078a3fca180c5f910950bfe28c8daa85bf074489b42598336351407c4245832e07da0eec0331fe5071e5389066822719bc808811281eb0b5416b8c0c8173182c2234009a01e37e2000c0010012093c05c841f0836103404582ff0586193c32986df0dca01d407a803312420b7c36140f5800202e4206808b08360b0c372832d02221b7c32b86530c9e0c9417f86e7083e002407a81c7196e36b46cf82d5089d071e20f801d0836093c667825504a2342c3348c4f19562fb416c8039013a1ba46f88465112212c480a40f5801e103420d824f0c42066c6288245045a17a449084630382071a05cc00101720fbc19240b986b6002405c82a701ea093c0008e170826022c17f82c30c9e194c36f824501c2077465b8cd304ca335a0eec1dd1976096465f41dd803a0a9c127825504a2094c1d78deb188e00e404e866905b237942328489046a435480840b986b603d400480010172108c20783032126022c161832506ae0c0432b907920c20de48328ce70aa212540ee83931a3a0e0c68944959c16094c662435b8012093c000807481eb00041ad80f487d70fac24a8e4b04e609c45f0449587d62f746cd82751b410fae1f5849504b609745f9449587d62f9c1318de887d70964130825f17d50a9e15383eb1b0209641308d6e854f1254153826504da367224acd551aa609cc6ab43eb84a2095c32540f581ea0fbc17fd0930116006c085849481eb0bfc004824f000202e400886e705860fbc32786530dbe1b941ce84dd09b603d4744803907d60824180842f12421ddc36242ff8002002412780b9015e0bfc43586e70c9e194c37283ef064a036c01f8033007a13541ce83eb04120c0421789210eee1b0a1f5c3ef04020cb421183eb19ae2fd412a8d8487d70fac129826b17c50fae6ad825f17b10e7631085f10b4208121adc60f079d07761ad897913fe146c4f8408b802202d424a4075847a08ec32780110585002600080b907de07740888101060202d4849810b00360b0c32786df149e194c18d83cf073a039c2d6841f0fea1fc441380751dee00dc0f980090386272c4f0897313b627644ef83391e4900260048ad080eb0a84151808b0d81002677b803707d607cc15490f10aa201d464b800880eb01d43228179155519163ac874b195116b6041842e873b0f3c414842f03e23dfa1bbc50f1b7d0b865ed82e10e9a1d446a142e19a161d2468442df885e1dfc1ce8245833608b436341c7838e16b420f8ef90f7d08b62e38089038907761f79093000202e431082070412178c2f485ef03ba455471f85a903423724327865309f6006c196835508460d441ab9061045a038401f803309aa154c3619098845b108c05c85a909f607cc2a88a2f1312298c52b8a5d1e7907ce26d855301eb110426e4001800203d41df82e107de424c52440f5800219141df884106360b7c17382e5058a0fbc83c909306e203d460a8383183103d6104859b040e178c849837107fe03d420f8795010609140f9825121b107ce5258a4513863d0c52840f581ea094c116888b115a07cc1c08c7a83e73c1c86c40f59a0234941bb8c788003191442082df05ce0b8417282c519a632dc18d8c0f19c200042098ce68003) (q (ReplayFast.packedGroup 6 0x9545b7801f16ee001c2f3859f21ae20cc5c5402f803e2ddc0038b2b004601cc5bd8b8304de08c4448884f005e0454037846508de02640328b811666161408b8b3d0836179c2cf8b8b0efa20cc7d2855280df2e0c0178b2b004609bc11888931226198c00f8b77000e00740398b7b0bce167c0378b870d121ab43a3874917162e1421482f110662ccc08b881680df2e0c01781151656008c13782311122213c00f8b77000e01cc5bd85e90b4201bc59e804b00e22d2c0d18427044e0c34105406f803e2ddc5c18b2b004609bc035c23111123b5c145402f9656008c13782311122213c42b801f16ee001c00e82c500d62e040378b87005e1da4595846501322ccc03d84a5019a028c59e8141207101ee23286ab0aa901be0398b7b1656008c00f8b7704de08c4448884f112601ac5c0884911123b5c003801d058a01bc1778b85083606f43ee8319171501be037804b05162cf2035c46f005f01bc025804d167a0c1c5b7401f9656008c00e82c504ce08c444588ad003e2e04092802f170e1d4c1a2402f9656007c5c0802304ce08c444989131122213c0178b830cc61d6c23786ad05061a2c59e832116dd00be349884b1656007c5c081250046099c118888b115a22444278ec10662001c00e82c5045615742ce8593170a0bec227875916fe0d2433a803f005e0ffc22884530346035c1148b4a803f2cac01182670462222c4568891109e007c59e804b023601ac0d1801d058a01cc5bd834107fe0e6a00fcb2b06620a0409f8b8300f61d84232800709e2007c2a9407b96560cc4140813f170611945c3807b0236100459e42819656008c13382311122213c198801d00e62dec1158283167a0a0459982fb023e01bc0268b6f05da2e0c338876d05121a6436142819656099c01182311122213c1418b3d000e04d41ca8b83050210043b0908a88032e0c595802304ce08c44448ed700e62dec5c3916b16de016c5c94281803a0b14140439584ce008c1188891109e0a0c59e88931226222476b86631c562e1c190891516dd0bb65bb801d058a2ccc1908b870ea236e209fc01d0456026417782fa803f04fc5a54007803e001c5954281894a131c0898b7e82a718cc5c5400796ee054c003407b8046099c118888b115a222476b801d058a01cc5bd916b16de0a2434c807b170a1d341a2407b8ce21db436240078046099c11888931226224442b88891dae007416285e50aba17742c98b810c6a049403d8b83050211942358b7f0cea18f4225803f094a136c599876b222603343438699000e09245b7428180e62dec092802304ce08c444588ad1122213c00e82c5050601bc59e804d16de0a2434c832116be2e1c5c2874b068901ee133875b08de1ac200fcb2b004600740398b7b05da01ec127829b050208c45c18b6f1122224c026884f1226054c5c0846f1b4e007c5c282f11665054e0a98b8a85df1574232846d16fe131488e42ed80461d1c4478b850cd20bb45c1826f0462224c4898b8b0ece1df45c38b810d1239ca176c5dd0b261de43bd863480f702145c5815300f508c600e82c5046101ee5958023003a0b1403d82ed046308c43368663171218bc5c142ed970217942ce888911223b5c427828b167a13d4025811d13062624284806e85170c3c1838b870d1e2dba0a9c633169502161a6801c80f72cac2ce859304de09545c18b6f0d921a640a9401d8b3a164c3d7889b171601ec042824f003a2cac137825517062dbc3bc86c90d320da42a38153a2ce123200ec01d010a093c03d8b8b11360bbc33687af00e62dec2ee859302a60da43b98779104a1df45c1863705da095c0df843916de00e405d41538bba164c0a781530c6d02160398b7b010a008c0168b2b030e2d02042c89b010a0f420a2c6750919021603d8b8b11361ebc0398b7b104a29e40428b3305160da414c8b2b053605145c1428b8bba164c0a681490c6d051603d8b8b104a226c177866d0f5e01cc5bd836905020e545b740998aba0a2a03dc07316f61ebc04c828116de0a6c5c1814516560bbc336802300f60e56272823281332e2c04c807b1486021459981451656008c44d82ef0cda1ebc11988891122224c76b884f122613045b786bd17060c1c1768b3d00960e541b4874708010e5608a814d072a01ba35ec5e70b3e1de486b88328983013448a8b830ef21b241b48465022a01ba0a2c07b01322e2c44d82ef0cda1ebc0398b7b0532290c0428b33028a00cc1b484c10ece2cf45c386cf0f5a1af45b7408585b21fcc5c2407b8ffe093c5c5889b0f5e17a42f385e50ac2167c3bc86c910660da486b8b6f04aa2cac03d8139028a02147bb47ff81322e2c3f98b8505de01cc5bd85e50aba17745c1825704de2dbc595818716821b3c019803916662dfc26e82d90aca12c454246cf80e62dec02b84470f5d02ee2b08057003617a42f28f5d012a04e405d41878aba15840dc8186888f111c5a5443996fe2e145c185e50aba16742ee85931702122c26a846909562bdc540843915ea1bbc760890c81331ebc44d8b8b01321dcc41a42ed8d161a245b78309170d02665c282ef0f5e226c5c5914f170619b42f3855f0b3e20d441887470ece1ffc5c388170d9e1a2404c8b790f160bb244dc7af00e6217c5bd488f8bba164c3b9902e90bf109c5a542ef971201cc5bd87af08360bbc1e8462f8abe) (ReplayFast.packedGroup 6 0x90c17a8b8509ba12c4557402f8abe1574829402d800e2d6c010803705e6416c5c4802316fe157439883611681008e0038b5b0d0600b42ae800716b63a8c01084811fa617942ee84db05ea3c3a010c00716b600845bd85e50aba177401186770c5e0a545c48ee50d3a3b4c8818b3305ea2dfc26e8b41170a12c42b28aaa8047001c5ad8b2b003a2ddc5c1827500462ccc08f802f058a0bd45c2865d0eae00e45bf846d235e12c4760893b126618fc3564039800e2d6c2f2855d0bba3f4c75184db0a7614f44cc402f9706008c0038b5b165616742c98f0f16fe124423680390c9644045c4802f168100e65bf8b33003a2ddc2f285dd170a137416b8b72805f2cac0038b5b00422dec7878b7f08da00745bb82750aba159438f8a5511ae09ec42d4023803a2ddc5958275000e2d6c0108b7b007a0bcc04c8ee505ee1cc4121905b1e1e09ec5c28b410cb62e245bf8b6f0eae1c7c34585370d590086595800716b616842c9838d00422d040e481a5005e2e0c01c8b33004602644eb4039805e2e0c595800716b60e340108b41034a164c2d081c9003a2ddc2ae859d023e00e47e98ea31e1e124c17a853b0a7a2e143ab897a80732cac0178b83000e2d6c1c68021168206942c985a1039216745bf849108da275a017cb2b000e2d6c1c68021168206942c985a1039200745bb8271005e00e413f8b33000e2d6c2f285dd0d3a3b4c17a8b7f09ba2e1425889c480730de45b7402f800e2d6c33b802d807a0bcc12140238aba16742c984910926131c7e940218aba15848be401d800e2d6c175800716b60074538800716b6007413c828d16de2dec1be8ead16f1007600e800716b62e240108023052200b43418e22805b2e0c595859d0b262dfc248846d1545008e003917716b500860038b5b00422dec0118b830cee0172011cb41000e2d6c0108b7b051a3a245bf8565003a2cac2ce85a10b261a8c236849100460714213802d13e62cca016c55d150617942ee80bd01962bd426b84dd02aa1dd41b440238b3a164c00e86a309222cac5bf846d0bca15742ee8067169605240aa8b331702135c2568af4804300745958b410042001c5ad855d0b42164c1c681a50392008c127827905222dbc5c1804d0d16197c5a88b7f1d4611948474023803a2cac0d2800716b6179c2f2855d0b3a167c7448b7f0aca271c12f827716de2e0c33b83070d320c2486b8023170e13ec4fe89fb0e5627da012c4b1160500760038b5b1af6001c1758b5a800f001c0258b40800f2d2c0378b3d005a00945c1801d000e2dbc12b868b009e425c1184007800e053c0398b7b037e0a6404e8427004a16742c980bb0072122c2f485a1060a082c0a98226803b01cc5bd8007037e01bc59e802f171200b40128b83003a08ac5bb806b04d200cc0a1823111123b5c6fd8b6f050e3d4a037c02f1712001c00e822b00de2d2c03881b700d501c60398b7b000e06fc5bf822b003a01c4029802517060b142f3855f0b3a167c14c830b084e027418f846516660c3c183834f0d42205c5b78257022612c45c28b8b0e0e20ba037c07316f6001c0178b8900a600b42ae80391fca119422380251706198c5bb82690462224c037891316de38ac1354071827204bc035c64b05f500be003802f00d604dc5a5406b805e0074162802d004a2e0c331823511223b04003806b00e22dfc0758469170205445a54071800e00742f485e50ac200e40378b6f00ae033c7bb406b810a00be00e82c5005a00945c18663046a222476b800700e62dec0358b7f00e22dbc0378299005d01be0128b830d16095c00380391126244c4448ed7003a08ac2ae8b771cfa2cf403d845108ca1204037875b170101ee33d81b705f500be0128b830d16095c0178e7d167900be003803900e600bc5bd4071800e00e40398b7b050e015c413809480df198c12b868b0d5901ae00e82c5005a00945c18663046a224476088891dae001c0398b7b0aba159475c80eb136a1194035824f050e2dbc3458e7d167a01bc7d88033018e2cca037c07316f6001c1438299004a08ac1528b4a80d712942ae806b13690096003801d058a01cc5bd855d053e25b45bf80310cde00940258b410c5e2e242b289b5046a22447608eb901d61294232806b8d72031c8448b328097001c01a8182805f209c8794025800e00942ae896d16fe2d2c115807316f60074003818716822ccc08a8031058a05440a7813717020bec59e84ad0c96028c5c480cd1d263ae2012c3ab000d007e4488ec11d71001e2f2859d0bba164c595802f004a2e040358b3d023a01c400386710cea2e1426a8b7f091a12ac23589a4800f00bc595800704aa2dbc34c801f16ee0074011834b00dd008e3b787630db9001e038802517022cac0358b3d023a012c2ce85e509ea007c5bb807316f600bc14d8007004608c44c189871122141c8884071803a007c1a68b7680d72cac00f8b77060e2dbc12a802300d5009600f8b771656008c012830716de09540354025803e2ddc0398b7b10be2cac59e804b005e007c5bb877b00e62dec0038023003a0b142f485e50b3a168403d806f169608c4448884f004a2dfc03884650aaa154c27d830d04160482038c0230bd217942ce85a100e2044c0d184a5044e1544105830d09f500963bd85e50b3a11fc33a80250aa61a4c27d407b803e1aac5bb406f9656))) (q (q (ReplayFast.packedGroup 6 0xa942108411084a1f2c6d782ad146e0ea2141c2a5084210441e083c50fae2cd41418b3705290b3e1e08a96854b0f040a8828d05130f8c54b4141858e0b4c6214113854a35ca05bc42508422e5c05b81130fee1fec2108151082210941e08daf173235cc6db828d059a313c0a0871b1d9200241f18a94816f044c3f687fb084210941e083c5016d062e0c5828905b23572144cc29059e30e2089c113084210946b98db7059e09ca089c3c1078a044c1448421082210946f042efa0fa0bba146ca99056a417a089c151082210941e083c5051a044c53783e314f905be009816f14290bbe6b082cb1b050bb62fc913685d73e6c43942d183a2357a15bc0190026036a15ac20f0426085c4f3899f159e214427e850f0a42146428f8abd15a62acc1928aa6852710445b18b6108420f041e28c2f0fae0a5414942a59b6e0b3462740b7972e2e6405b429f9bee0a6e16c8c4e85070a0c6244299815e017a0f2cc331ae60b246b341418fda0f041e28ef5028207944a7428d8842107421283c1078a2e746c28ded173e0b1c1468dc7052b1fec3f680b685270b4c16b8d86852307647908fcc83cb38a410981e4851b383416a8d84851709fc34e428986e60dc432b8eba850f41cc6d8428398be0b5461742818662380416a82d318d509ee0928cd920ad09e6546827786722672139c273084a108c68542739a9e10846fb426187da1b0c76787bd1fe1095e3a087bd2339094e12983b119ad094e12b8d2304a6331a12bc25704c232fa138c371057909ae10c8081038500961ef8f7d0f6a1edc2c387c30c2e180c0e8869f0a6600942c7887f0f46241c29586d10cca0b5c2548ecc804b0744012425f8c823cfa0fbca0d14a629942fb83e103b2065c0fb8fcd124e05cc43f8e7b14c210543d1891703da17dc3e28f670c5217243f287990b5e12bc2bb8a5884ab1f140e883e10e2a21fc46183a90f46105483691a9067e1fe211ac219011a0d8c85982a10cee0aa2118c51b0de601aa113c367229101f61cb807d038507ce2fc91372272407c0e781f2843b15cc853879902e6045a0f9c0e71edd06fe48c85f4837b087c8a241b78faa0ef20c5c6c11ae236d41668c4c830f031c43c88f11f4241ba0c1c3db07aa28a20aac3d515d1054e2d3859911b105462088712829f2b2c5d18a20828b41d483541438f520b4416c8d60828302b402f413783b20f5c8b841178c063de206cd0ad1cda117a05dc41f083a3442054c5bb11aa39847da8472813f341c5e2811f183901c633e82f51c4501ae2ea85d71eaa12da023c0a913c601c4035811d0152011c70289e3013e40dc565409f8faa30045618a211afa058a023c11d00e2011c04f86030fa21f343ea85e1159630040268a2102e635f415b409f808e0474054807100d6277c6008c851cf6045a023c0a913c6011c08e807100d6027c3e08603111a24643d187e50dda075c20a81ed017a3d640b981370b3616e408487d10faa17bc1b98171017603ac51040bb8c460fc42f785eb0bc2202c6b48fe303e62aba04fc04715a102762de904a812b05143644047823a027c60083f3104202a43e887cd0faa17bc1ab8a411ad20dcc2d580bb030a05c41e787d30e7617bc405814114821ef42d587d121463f8c38280950f061ad435b86750a9e027406c80468283025433b90a281770474410809f1482166405d41179f9a26fa04fc0a913c6050408e87cd0faa0f3c410807100d61f440a185991442027c39b9068813f0d7c41086030e1a045c386809f03ae1f042f082b7171e05cc43f857b082a230c34181ed075202f44af41178ce6045a0a1c141023a02ee3e687d5079e0d7c05d4141815201ac51089e315860f840b1413f801e3eb204ac095214502a6038806b023a17bc43a80a90286288430981d70c061f443e687c10bc20f847e6819710fe07dc20a8173208a012c56185570316241c27e84a721ea2aba054c07100d604740a08151028602a41f0814e8213145c084906c8153203405485ef10ea28840eb892720b234c45688ac30ea604fa0a1c14302390546038806b023a02a40a0806b02a20f846994151823a053e2f78875144105061f8811c8153050410c85e101522b2c5688521133505060a081438bc202a456541418c0618ac48b8e7b0bde21d47e68a20827f1704301862b005e246209cd18f126104de017908c824b00447cb4121a1b643fa08ec7d50f9a0f2a05dc8210fa617841f8873b0176428a08bc82120ed044e20e8e0681d7076474540cf8b36412a05dd16101321dfa054c8230439026633a867317bd0256386877e810b17e445d862480f717e449240738b720e441ea8c4480e31f3456a406f83ae17dc309841511861e8c483913720de0ea43f187e50daa02a415a878b0cca228c45288a71d0a211c42487290dfd01ae3ea8a9680cf0844266405d9dfe0712026c5bd1079012e2e0883c807324642c6402f8c061f042f084150f4607ac20187e2805b075c2b5402587be42547be40238e9a14aa010c3f51fc5007612e8dfa800f001c5ad8021052e001c5ad8021006e17942ae85dd00462dfc0168b33005e2e2400e818705262d0487d8565170a1374012401d8072001c5ad8b8316f600745bb8273005a2ccc0118b7f0bca177433e8b8509ba0b5c2588a5904722a1a01cc00716b600840168b3300462dfc01b85e50bba) (ReplayFast.packedGroup 6 0x16644f8391068d010e03284750815001610f91310b7a18140de812105de0d5430285bd00b2255c10f80432262001202cc21f226206f487e8043024204ec49c90bd01b2352c04d80590f1a39ba06cc21f2262010c30280059e02048449c90bd0d9216f42ae861b1ffe1e340028921149d010e2de8605037a087c89880d922c219443278bdf08be010c780813b045e14d427e8939217a157430d827b0fb60efc0b38bfb0776062a0b3ca7314ee29f454682f314e9048610f9131037a16f4302808306c642f47808099060a43f409d8939045e14d42ae861b02420a8c178830902ce0602184c47900161efa178c5bd0c0a0c1487e855d0c36194432b80d91fee09ea090c21f045e44c40de85bd0c0a020c1b190bd1e02026418290fd027614d42ae861b1d4a0bc4090413b843e16f40f8822f0c0a3c0449c9131217a06f409d853515ae08bc27e8ad106160c24557430b94462ac4552845515750c261798ab8860b22047de40998c0a16f471c809901b10c063e186fd11290bf677485cf1f7d0bce39587c30bfe1bcc24c858b11d6256439c40698b7601a444e42f1a15a195c3c7827a85df220433390e7230504ee12c841902750bb62de900122c203620e2c5c50422066c0e242d18c0e1872019c15d0066056a0a1c1431b8a1ea41668d82859f0004165c3c514f107be32881ee858708641cb8fdc840b003c00a80e2815f02bc10242bd8f061a4c3c3428d8a260c0212ec28d04ba096c5d8428d975609d461b4289975a30d41318c4a850f006400980e28507460468841059dca08ec01b815681eb152478e408b85de0a1a000c001144202dc07a810522de0d9c16781d70116000410383c1078a0a244ef828d057a21cc8a181ed03ce2ab42fe81730a861c3c14180d5157e1e0c1c98da300190af673d82c2851b45bc05e80cb05062ab2144c2cf03ae022c2fc89d103da278c07a810506ce081c05b83c5017a032c55782838a863f9c38783650d3a01d2082c0f5059e022c15e8001040e02dc1e281050512266c51080c503ae1f2c1f28283018a075c161887f082a230c8a181ed07522ab42fe82ad0e1e2afc1ab85c105e20032144c9bf1e82277a082c60917fe413482489bf12e6276c0b089d881eb022c15e8001059e081c05b80f505122ffc4df89e1020a25ca144c00101ea0b3c15e828d05122b22146c00101ea0af4167828900020b3c15e8207016e28744cb810587ca0ce42d140f5859e075c04582bd0f96000407a8bff05a20d5443f8415051a0b2c50e9143155a2384393872b020a2ad2168c2cf00020af404580f517fe0b44146c28d15910b461aa82cf00020af404580f505962ffc00082c3059d0b2e16781d7057a1f2c0008207016e17e47a08d11066628240418fdd085e05cc1e98fb885873f3450e40f5937e3d0407a89de837706ec74a8bce857b42ec56b4207903a081c56b42b5801a02bc03a42a58082062a143c2871ad50a463288ef6851b3d0450f42899e8225fc37b8a1e840f0b3c000820704e33d04510420790522b2a0a8c23b22ee09aa07acbff13c50036006815101ea342a102c03301c505460068cf681eb0b1c664408b8002288485d82cf016e2b5c1f28163158642f47a08aca80eb01d407a8cc905a6308203accbb22f6304a000c3ef0002182403a80b7105210bc75f859b040a073c1c690610202411c2de815113c62b0c73b8f4c800305444f18acb059e075c03a8443016e0f041e285f9111a246420a887d03d607b40b9808b0002081c18987f50fe208242cd8bf11e862b1a11fc28d1335022e05b83c5017a41d430787f30b5a250203ac2cf078202dc20d823f06a2108c1d083c5149e09c40458075058644141294271878202dc849837108460af211fc423016e424c1e082fd04e1081e1898621085e022c103820901060b0c2f486530909062e360818a82a30fbc5ff8acb033602dc10285ed0412424c22182cf02a23cfc4b78bb9047e42740888fe105120a362878ab88513265428385010a1a26444c98ad108820d6a11fcddd033608142f19093213a08fc6df89b482a34274088899f06ee2af205bc3c1078a05441658289041e086414680b715322a54509898f0bfa0b4205bc3c507820544144820f051a08645ff82cb016e3c3c0eb8291143625fc50e80c52046143c28c85211432285c21e8a1e8523075c1e283c102a20a24107828d04322ffc7e6887f082a3a0c56782ed133d0a3653e8a6f1d06283a144c3c1051a0a2415a828d059606141e28a79016e108420e841107820bcc65782a502f22a543e581d705220ea450d88c50426085c43c89b505da2afa179c2b5059606141e283c1016e3a0420882f31c0a32b41be8ca085e70ad420882cb030a109417981a519650bce1e280b704fa10442128bf8856b0a341e282cb14f2108420884250782274c4ee87cb07c617f463081d705220ea44df88c5042621e489b8972851b054416583c1078a29e44f38a99158e0a3415a816314490b2e0a88ad7078a02dc1e08f0f01da2a5c53c82cb15950bc63068f0f097a1d52165cf430e7e278a13ec03704fa08ea152cde305960b2472442958dce1b92149c4bd17bd0a0e2fc880303d902de1e28a79016e0a9414180bd08420544208842507820a5454c82b503ae28947e6887f082a07b42e58c6105210a0e14982d305050a5616781d70f72)) (q (ReplayFast.packedGroup 6 0xdac03c42b392d22282148c3dd1e6a0be42034165871e0cea03cc6170b6a155c159819505220e443dc83dd00f221b44378e61120a19ac45c88ab0d660e240b28384872b1cb4397892c86fb1ee480e41658d2205921b4c1d107be0da21bbc19d00ee072a1b7c99f09da26521b4c30b14f10d4e29387b082cb1e2c2da86170bfa155c2b4879f0f92252c4048eed0daa0dbc0b285d885f323242eb8ea88243048453c42ef82223eca011c7c30bfa23941ec887310f60f5c455896300462012148c5b50fcd090e0ef83f5107100461488011048617142fe8557152e075c1a9899b05de207c279830315722abc30a849920de05844398a21121223d43e28ad485df090c2fe829106a6266c00882ef14420da440d8a9703ae17140238e33032e128c5578c3b1ca22ae417c8aa286d32b4454b813d15a90bbe1ff821105dd0d4e148824300220ffc10d82efa0060f2a148c243204a0bbc4cd8ad1067e00441218291068346a451042ef84860bbc1af8ab885df0044121892f15a2086c8018ad51aee2abc1488a210a0607442fe8e33062e0df443f4243868217f4008824303e72b2c0cd885d1e8e266c56890430a422464491841511a607cc53c83c3152e0f5417942438682011c1b4873b07f6205c008883f06a6266c0cd85630f560ffc5658ad5157238bc28789191246105446981f314f2090c55783cb07f63ecc0ef810705dd090e71789190f4623b42fe82430c32397c2eb8f8686d30ffc1e583ff106a011c1fd881300220d4c4cd819b0bfa3e64190830f15962b448d2833f05e60e046cf4353868221740084341944207441ed892715950cbe570816115bd0c0e40f8eb285f316cc1a087b311050aa6353847685430e3c1e442958e2e1c22148c2111e9d05363908a11147a28ec5198a350dea0cdc06585031a1630840a68d3c84ab459487242438a32031c81141a18a1e07ca0a4c3d515cd050e1ea89a08023278c00881430ac606141ff839b236e05e440f8cb08287050c0bc85fd062e28820a1c563030a46dc1ff839b02f23244008821502f216d44cd83b115a104f638a887f0f463fbc12a408b82f216d40ca83910a620be44378adf15b61acc827401193c605e4008808b07fe158c0c2839b236e32441118f470cc1022e0ca83912066109a008c0110116246c73091b71ed1022e7178a01205228e2008c3ff00220e54716824280230ffc00891b70736102409e883503be0fe43ea83c310720c0c187818d033e100c1b9909b0802111c1ba83530292050c328823c80f317f476a86d70911004600883ff236e0e6c0ef83f90cc20f0c41c818d0b56067c5fb8649080201e404582bf062a2f5c01b82a907d60a52045c7d50806022c148837480f3077c1fc8839031a19841e185ab0c9210045fb819f034201e45b882a7052b27248198a64827b106409e80a884ff17f40f5811d82f2278a008c3ff07f600441bb85ab1072077c13f401187f60ffc0088303061e38ec08e83ff236e0e6c1ca8371074a45e4114411d87f638ec08e840306e60dd41a98a268023004413fd1b7072a090e19789e280230fec1ff81df0cc20f0c41c818d236e100400889e315963bec527401187f6077c41c85ab0c920e6c0cf85a10cc20f0c349807904fe0a5c33b86311dee090c008808b06360dcc1b487f50d29022e223829480f3022c18d8315057e0dcc03c82a08117111c0454409929a102409ec13d04510e564f4839515cd112e1fd8937022216ac10444478fe620d2204c40917ed0dde40a8377102d10f61fc8e5288730fec195442785f22b9a20ccfab08130fe42d58f9888070fe40ef83bc88032a2481989ce87cb334c684826317810c661fd831887af1f140eb84071192232c46084150f460ea47f7893083ef07dc53343b1867e21c21d7c7191e3d0eae0818e6480d3142403443a18a821cd21cac1950a950df63d188ed0de61f842b28e74821b402c086801a83b70f0c53c41c5811a0d4c10d819b02020714101815703b614b21bcc1d710c50dde3e6883486e70fe4463417b965221a40bd436d8b9644da1b4c53d03be20e407d859b0b523cec5eb4361822239521adc60303ae1f141ea835b1d8e232446588c1082a1e8c57283a9208a3d9c3f2836d0da6029437887a086bf0fdc29a874309f2169c7f8435b8c063fbc78c895a86af086425f435187e23e321a4c505075d0bfe06382fe868f1e8c20a8ffa868b075c8a1434181de115c28588fc85fb16ec22b872b0f720bf2192c8bb23150c7e091862a8633424c7f0820881b31f2c06c430d8bf2410a185c0c5066a3cd206cc1d70bf2227c426880312e207b446980d8827310543d181388613075c2fc83d7127e101c18481ed02460464481430990e6105473d89190b050c160238fc485f7148442642f3867e44f482141e3816e10ba07dc0d10942078c07d902c85e31c0c47942ef869e1eec3ea873b04ae0aec38890e5036e44bc8b190cb0cb2004c11c86bb0d0a0bec37d8780853b1e6408b427b87da0a720dec4151232468a0c9c0d11e71063e27d85a91f31059e311882c827744dc2eb8b0480b30f741c885b900b104b63e3825b09be1a3a090c0c503cd016602c84090b963fe2054cec50b563eaa021ced9119e21944668e61067e01940218159034e04b405486a5031e064c0bb8fd481b3048c203409b87fe1982012ce430049) (ReplayFast.packedGroup 6 0xffc1fd8f4706d21f1405482fb15ca0ab40cf8439045204446988b530caa25f44fc806f00710da632a8a0485f7075c3e280a90751067e39d885481531f142fc8011158623144608bb910f2256444686290c5640fc7ac89290fca16bc25781730f3215dc4fa409b8292026c0cf80a905d719544e0825512f902a60a4801115860ffc05482ea833f05240cf8369061d067e04d83ff0292004456180a905f5026e198814907fe026c0cf8223063d0cee5028f2f14790c7e2fc865513820a840e88715139221fc73d8415122e07b4314862b0b6e02f427e880f13dd067e0a4801115860ffc0cf82eb8caa27a204dc02100222b0c1e9809b05d63c8c1ed8a3c85d70bac7a38aea8137052404d82fb863e27a204dc09b05f60c3e1ed89c085f7026c1b4814885e728d422b8a3081371f7404d414994020de4500802107fe3d1c58e866115ce0524064c7c503ae180c1c88011080a232446588c1082a1e8c1d383a9207e1fac494402195a200840648ad7159617e4510837d1f921d4c8d441f3934201644de402181920044561833b0b822b2c01085f907fe053c0b98121152e2b5c17d899a829f2b5c02c8a9680430cec06483ff1596004456188330ba63ecc17783f501ce04e485485f90b8200844de89b107ba1434707413787f61e9a090c19b041a38c2064cad101920cec0908183159617e4179814f02e617e454b899b144204dc38a82a1071a39ec5278917011a18ac7ec84fd0a1a13e455c41218676048456585f903e5048689480c980222b0c09080c9067618342e0830f17e20fdc3f887a6861f05cc0a7412195a20044561833b0b820ffc56581210c1626b418787bb0095048656a8121155d0c3e0b9814f01930cec5d280c913720e142fc83f903363e64073801115860ffc17781391622143c80f8a8b078620d44d6843d0f761c9c640812b160d03261fc833b03363e640088ac30b8204e4064860d06fe1e9a064c33b174a004456182ef07f2066c7cc813921520e1407385c107fe20d44d6843d0f761c9c64080c90a420cfc18740c980222b0c06489aa870b2c6c19d8ba5136e0cfc0088ac307fe2e944db8b1b07f2066c7cc85c105de04e458790a90a220c3c41a860d06ff1fc45f8430f887a0c3c6f943798d5e28e219dc9e315960cec1b4c88d122e39ec38a8a2084872b9c4b58b1e815308a41b987d50cc2090c054894d063618342cd84030fe242c219dc3ff15960d74419833b07fe0fd4716839b1c0e0f7456b435d95960ffc0088ac3033e0cee4f1831f80e62a5a185c9e9004a2bb2175c3ff033f090c0cf85ab0b361984324860d0fe2412a168c6f311da1e8c25991170fc1043e087804905a10ace10d911484ff1e644ae42558bf2074438a887f082a07b473d8917063e46a2118c2bb04a907e627f8f92824317e409040b982fe02e20d6cf57159d068664182b282f724640b985d708621e8c8ac87e28187031c4a385f4817f0f543e281d70c060cfc1bc830b080e02fc06188c91196230420a87a315ca0ea47ac817b0fc904e60be817f1fc10326300812b019226ba095c5010272421a064c6010a2e18ac48b8919035e105447687a3210e03244d940218336077c19f90430a42248c4698867025605f40bf8020805f15742ea8497005e17c20b1c0c704623fb2096c3dd0a2901661ec85f90f96200c5d74025911a246c7308917115622e42dc87b907ba0e440ca8059004a0e2444f9009070a06b40ba812c8273247431541218a2e18ac48c841511da1e8c064411d9182246409c83a881931f843cc86f30fca39d4793843112a900b685388610ae50096064888c80473af438e4011802200b408e8023067e0cec1ef816303a206842fe89e3152e2b4401285c5213e2b54439882520de3acc557411d802217f419d802d004a2b541e18368804b0f7c2c7853302320cfc01281f8805b068408e8a210242182401685c504223d1431b8011067606842fe8a9715a2075c1ec833f09d63cd439580c704072ae42938aae805b0cec01689e2824344a408ec1a104fe080c1e1811d0022080c0ed83ff024210544658e2d0815076e19a81da84072b540d0820304ff091c510420386760ffc0e2ce2d1c4d008e19d83df03a200440d085fd128623ec8628f350e4e039c07780c715c2261456f40119336004419d80230342086c6bb85c50bfa07143048f451e6218dc27e8535155e2b445518ab90b6610cc7d3872b08ae252447188fb0eae11c20e2c33b0046022e7ab8ad4804706842b183ff1442086c0e24011867600440e882eb04fd00460d0801100463b2c510402383420ffc51086cd079500460d080110fba182404580231441022e03c81a08023068400880798d9a2882016c83700f1008e19d86170342155c1ae8e11004627a44fc87b913de0f7479f81d70f9622142d9845712d225bc47388c306fe0e9a011c0790675004619d8011138228a451d80231479004600883ff105e06842fe8557042a0d742749071011627a45028a0313f200b44fa41c58b8a066c0e281010732469c10141a195960cec71789171156068479f8a9683430cec56581a10b620dae8638a2083430dac19d8acb071e066c717892311a6246420a85d305de0f0c4cd8ab9034229e21c7c5b107ba3b4456a436b95960cec7178919082a245c4558ef104fd0cee0088ad685f307440eb8a2880f3)))) (q (q (ReplayFast.packedGroup 6 0x25c02980551f3102a650188371645010e2528029002600441ff8747067e20bc8d589531ca2281c27e8b010722010a04cc247013101fe0548029002601fc5108715094621fc5848c8315bd01fe01480a900fe004c51084a3160e2c248128f57161501fe19f91a900fe28f2054c0a9002616f40618a2107b61c54443897115ae3f5c56a40c380260c0c56840a980520cfc1a0407f8c06058c5194029933601fc01480130c0a16f421b8435081e384410a8ec315a22b5c55c8aa3025a2aba052ca03164625ac574409d87aa0f74576407f8052004c03f809d13760844302819b1d0e091c18c89a1137a3cfc4558c84813b004c302806707fe10d442e882e80ff00a4009807f137625f441b89bd013a26e481289a10286032204ec02900fe26ec4be8837137a0e44009801107fe0d6c4d0809983be42dc061407f802618142de83ff086a1b3410a81f1105e0fec7fe834d079900a600983ff005201fc012809d133501fe014801300fe026404e898113763d5c4de409d8436191a04cc07f0052004c2de830309e624bc81289b1135626044dd89a1093218042c48c8480ff00a400983ff0266207c009807f01b100a600985bd0052026404e8aaf014a266c159821b1d862b5c840837c814b004c30285bd130228ec159821b1e6228d47618a31025a2b5a04ec3ff1c5a0f245104099805202744cd8ad507fe004c302847b105e3cc410d80990026181455782ed15a20ffc37983cb07ee1f7a04cc6030026086c11784fd0c0a3cc41598a33147628d4179814d09320d3416888f71d621c9c176809905c1027601480df0026036404e807f95ae01fc510409d955e03640668013216e0ffc1cd8e2d01ba18141af80c301520784052900101390296379850317f900a600980e90052004c2de83ff005e02944c089b9044226f41be8b0d0e5626c2052c3ff002616f401780fd0a820e841e1913f01ae28ac1fe87ef00260ffc06680a9014a1424716839b1c0503f653c80cd066e0d02014c013005203a66bb899a8053037401480df93021abc4be40dd819a036430180dd13d204f44e040dd8d5e060c0648a2881b328f43578a04819b28ec3578a0280530ffc00985bd074220bc8c886051c5a0e6c85b80290152030c7ba80a50a122b42061c3f7062206da054ca350d5e27e2052c9ef0d5e28c2014c3f70746150425283d1058a0d3415d80d71bce06dc6e08c590bda3abc05284db114a0bd442b8d7f0052033204dca33130228fc5188a350c0241bc30b87cb093221cc43b8349121206bc477872f0e5a15642ad809b01d2397a02cc0c70a36180476c88cb11a2105402c407f8c0607441ef869f0f861e6422f8173056101660c38fb703cd00e630184150f463d442b6402f9d86206c1d08220804b20940994021865e28a2009cacb00222b0c0098a97004a00e430680a90b8200bc010899b00b215d42188f4707aa036403f4059807202a40108f4700b101fe0eb8461004a02a40cd85c10bf2008458590a7160216dc622838d0392018434088db162501660098025005e17e4010817302fe07cc5d780590c321054585891900fe2494580407f8e1e14ec03f8e96815300bc00980a9145209544d040a9805e2884184899a80bb3dc402e402f802602a40c182f900e6009401c860d0bf2008454b8a2111be24fc56b893d22e616ac01740a987fe009403985c1024205cc42e8013029d00e60099128805f1704122840502e60e3446e90628027004c01c802f1596266c2fc83dd14420dac1be8fc903f616dc393851915722a8c2928aae80732b2c0098025005e3ecc17780e700720f0c4cd8ab9120229e201ccad5133622cc55c402f805e2b2c2fc801300e600940108a2109723f242db8aa308b60c7455c8501155d00be01280730b820ffc054401395ae03f41ff8013044a009403985c10042187c3ea802f103218341e18be5184a266c0628a78805f2b2c00980fd004a01cc2e0802f0bf2266c25185f508c2030c30c817b147900be565801301fa0ffc4d687bb0b4e008412b873b0faa01cc012899b04aa28f4519860b19020bc42948173225e28d4779858d088a246414e81b0802703f401280730aba18840ef8013163e26f4017860d0f9e17c424b803880ff1284853843f0a7605f403f40398bf20f0c7d982ef151e039c58980c5066a143c31381290afe037a017cb2507fe20c458f85f903be188401280730b8200847d982ef0272039c58980390b1a143c54789171232248c1a781af11a60594536802f1616031c230812b013601ac3938b010dda420a017c60b214e00bc6ba8b0080271f541fc83ff06e601cc01280210e763d1c12b89ad020e1eec09c804b1902177c00983ff07a1004e1a782bb04621c1420182af06ea3bcc009823901ba448a07ec02500e60ffc56580fd15ae00842fc802500e617041ff8f29135a16ac51083c905420c5c1c68a4f02e63e1207ec5c10153066c0ef820d116e048407e8d451e25026e24c81f880e70044561405d8336083445b805c8073004458c8335203e37bc28f9193161500964f18039004a01cc01c8242804b0094565407380e60c2a012c3a30072009456b406f8722281201cc021029200e41ae83ff044601bc04d82ea80df026c1ac806e81370c3c4468391123d00e6198814907fe026c1ea8039044601be18f82ea807300840a483d50e76) (q (ReplayFast.packedGroup 6 0x41c02680c30152029455786f30b8603dc0b684fd0992001456183cf21c21c9c551804f157103de05480c3014a001410f810712ea210a052c0c3015230040268107008e2abc5108351014902de06180471f8a02a2052c99b02c22ae2032c1d90aae15ac55c404f886617ec22b8948809b0044083804d099e2a6a026c107009a41c410f80a5020e01341d085af20e2085410f854112a62b0c00885fd02f228b471687e8809b041c311804f009a30ec2cc901b002501364f1804f0186300430381071ca201940f880b70822011c40887bb009a05cc07b4065809e030c60081071ca22b0c0bc80f6809f181c083804f00ca149c61d863b0c8a165c1b04065802227ac008810700ca08840f88ac31ca2046a032c01113d600444d1804f020e030c3e680fd1c5a019207ec137158501960ca80110dc603f43cc80c5075e29fa027c1070186013c032411b82f2268c5788af3092a28b2032c3cb0186181c0838065044218e42cc864880cb030c3ea81070022181c728861b1f56077c20c843d0b32167c3d985f101ce18d418d849709fa019485b8ac313d6155c2da8af115e6185422b8f93032a1642027c743009d045e34d832a821f2f04684826f1975008e2ae8022820f02a43118823002503f60bc8e251da901a65518ab900d2293a07bc99b14422a8c24a8ab8819304048af40c38c46004a05dc1910b723e22050c64d0ca61c8a02bc057036a0282059c5b70519028e8698efe809f0d4c2cb8c3a803b028c00e804f01ed014634880510491022e32886570e3901e63018f9c8027022c00980010151004e0458013016601e456582c507a22b0c0bc8ad7018602ec51040c3958605e40d18185042e327203cc0b30116004c56582c507a220ac20f84250846104c5618179034606141e78c93191e3244568833913360dec1c08ad7071601e2009c01301162b2c16283d103e2085c0028a2115ae030c064845f0f32035c56a40c39eae2672009c08b020e030c16283d1084a108c1e7861b0c0a16f40028013045e20ac07e809d0e4a0eec006410781162b2c16283d1084a0f3c755859b0826426c31084230c0a0014009882b0eba03f62ae82c50c1e01d41dc8023a2c2008a076c25b1ab503a61628001079d02ce0598aca8187030c50e40df889a08ec02081c281bb194486740d98332251205fc5c11e1e12f40d840b395ae022c054800101ba278c0e880b315aa1f0c8ad8aae816702fc6bb80d9016626ea05fc5c5017e35dc05989b881bb00044f18a21058a430c1e740b383a23e6c059887306d9036630186f50601035e7868028819b03444a28199033a064a064c173017500862e08020818706b4566402180422fc205dc1d101663e6c4398f26811702ec04540b387ce18b2045cad7011602ca05fc82b1d6502ce05980bb859602a2059c0b301522b2c5108ad5017629e410b85390a8a2b441df8ad7155e097c54b40bb95ae29e410b81a301762b0c0c28179193a0efc2098a9707c6324a05dc7c30c06085c00281f1045e20ac27e8aa313362b4417e8163040502ce56580a913c628842e287fd07de178c3ca80b281730fbc22e81111f9502a60088a9a814b00444ea409d81c2182c5f2409b8f862c1204cc5fd0c022c0a04bc20d04b101fe212905880e7106c05d406f82623fca033d177038d01963ea840280b30b9414c4055825e0772025c5fd0911010e2e080b88073171c23e402f8cf243e2014c60305bd00966038e1d02361baa010c7910095004e78780ec802301cc0178039002200a408a80130b7a010c012805515a23d14775911904220be4557878900420a3c04d40558072010c04e802f00520cfc20388c9119622ac20a805503ae3cfc3d2405580722a5a012c043005e00e40088029002616f41ff80551e8a20947758025013a0454716839b1c0e0f1c0ff834f190e37b408d811917ea3f3c62e4055807202940178029002618142de83ff1c5a01645574043805e00e400880290026206c02189ed05f22abc83788731cf638cc5104043802616f4761881b022a0ffc09b8220805f004c00885bd0cfe2b4401c8029002200bc009809d067e46a420388c91156010c3dc85711e7e201c5708a290e4e269a021c02900222b5c017c0130b7a19fc40d802f13da0d0419f8ad0805f16f440d83ff026e00ba01cc043007200440148aaf15ae180406381db0521010e00980110b7a19fc01c87cf0052157402180b9048e2b5c56883dd00260cfc8d484071192043c2b88a34808700e400887cf0052045400986050b7a186c02183c307ea29e45f280c507fe38b41cd8ad707ba315a021c013002216f433f83c301f900e600886a9002500468948ad507fe004c03f80110132091c014804313ea281c06387c3114200e44b44043802601fc1ff8099106e2b5a008c07f002618142de83ff0022066c1088067017244ec18c882e8023010c008805500de2bac6028b2480ab004c02a8a07034227a202ac09d106e032457640118086004c2de830315aa00445018ae902aa0322008c02900220cfc02a80bf13d1015601480130722065420588cb119a320c7308159043a2b6a021cad507fe004c03f8099048e010c05481c50d02004c29f8247005218142de8a0716260e4402a90a7087e15cc0b98799022e232c4378165034e29b40308f6a80ab281c1fa811516020194285800312ae) (ReplayFast.packedGroup 6 0xe05480170096083c0cd800307e60cf410440038006005e02590c3152d000e028804b0006083c05c8ad70bf208fc426400387de012c62881cf041e066c0d9909300060e5c72680170072021c01e817300f900f6025820f18a2073c0cd8209212617e40f58415123218ac08689648073012c0cd85f90396070c2d781730859000e1f780390836012c01c8003041e424c0cd82090c4231442f4805721860dc400b81150c4600f40888a5d1fc202242a98d1519ba0e0c696403d809600e4001820f2126066c0d9820900a6031c3108c510bd2015c20f828280070fbc0258039041e066c3108c51041217a40018429060e02c46739175179a098c0348d488007012c8618039041e424c1b88c510bde17b42f485e3033606cc1048017022a188431181110216006c7438ac30006297405280c9007a010404f822d0aa5032652e81150c4603242a985510b8e08b42208491046e05cc01d85a70e0204e426e879914861e5c14a40c9883e3502052c6c9144e12d4243822d0076027a001c04b041e066c62882090222424c0d9810b0036005c01c80030bd2188431180a5022a08ac034803d00820f940a4822d023e048c2a98bd4814b107c89240698d92171c7954003809631442f4820f0336082408a86210c460c8402d81111726443c2e389650aa634ec69f8d0700061d4413a8a4c80730fbc025820f033618843118c51212608240d985e900d2014c01c80a5060e02c412980c7806e006a058c33101ce005c2fc834b148604440628a5d1e290296217882d040e0f14521844d1b4900e601c86c880d3012c107819b0412039c0d99093002e430c2fc86230396070c73485c10d920624296804100d20cc418382530696290c08880c512ca3c52034c42f0272369441683c5148500e651384b50071005e1f7804b00a22664107819b18a2424c10485e301ce044408589351d0e0dbc561400f801e005c0a740519b52012e054804b008e3f14025844315aa03240288ad1009e018a028c04b008e3f1456885f913c6012c44680a502e6110c034899b00a22b0c27780470c46148406380cf084a02c2067c44307e641ec40987930b56026c2f1820b2116214a058c06913c6012c221899b0a4217e41f9888d014a05cc0288ac309de188c05840c78a4217e402583f3014a05cc2778443008e01a4311860b013641ec21280b1a126112c1b890a901f1029648c841503d6075c54b409b8b321eec41e4051814a2b52025c0c707822b5404d80c701922b5c1f789e300d2012c0288063877e29e2028c88d122e22ac3e187b91002246c7308285032a248c43389190f46105445c85b90bf2184c0628141064646540f385d103aa074c3cc86650dde05dc4748051157204447e18f991c76177c06740518d1a065428784e708b2049c0d2884510761e2c44b8051070d012e3e18747111a246c73089190d66245c45585b90c262b0c2ab81790ace012c3ce879b0862065414287b9027a23a40d48a4f10022a8c03080630d7e123c55c853b072a139c55788b101ee02c2064c0691335026e063809b077e032453e804f15a503261f783bf13c6223448b88ab0f861ee44008727019204440c7849d155e03dc53c40c9911a245c4558ad10f86013c4a88a748137278c44689190f4601a44cf899901360efc4c640c795ae02de4f185f90b7204ec54b406380c2018c73b8a4f0d7e14bc24740b1911a248c4338011018e146417f812700c60d0a052c12d152d01a605482131f0602c4109844b00d202c418289e308862b5456884430b72032454b8aaf03ae02da034c0b1060a2b4405889e309de084c1f980a521260dc455c850d00d214f407ccd2d1a2a0dec6904069911a084c1f980a51236235448c8415152e01a407e8363020d032655d8ab71526042455440b7816e15f408440b1815202c4064888d1236398448c86b3122e16e41098367059e184c1f78101213a3e0c083815901f2063456185490f723d0c09e8a90819302c41b382130bf2279c7c18118816302a410980b101920fbc84e8d6906aa424c2cd85e3039e13bc21787f12062412c56140c98162084c1f78f8302020d5407c84fd020e2b0c4ba8ddd085e245c1e2820711562732058c2131f06059c10985f902aa0fbc080909d1ad20d5421780f9031a073c1e7838d09fa39fc058891900c210545f480c882ab0d540aa415986aa2b6454c8107025a2b0a0aac9e70bf204663dc821307de040407c84fd13a6041c1f187cb0dc22b0a083c21307de42740838d6880af0e5c02b401d823200720a7c911030103ce07780f2803300640b74035806a06ea035c5cd00d505363ec81cc829309741444143872e08d20a0c603226d03e601980f8827b155c0bc804b120a119c0d4413b915e3cfa05cc73d017104e6162860f1d3e01d209bc4230c1d04ce7008281053609ca098c281053e3802089c11302820792096c5b102f204ae4bb912a82533d5c514411d83ae1f1408e8916824316dc192411b8bee190a083c5e30b363ff2081c6f50196145c8ae40fd9586075c43e40f7868e06fa027c603009d030e67e842319d102de2ff856a814b040c1d585a9041102661bd8d2a80cb1094692404f861a246420a87a3027501368cf888c800b02a406190bb016e2b4456a80a5020e03dc06180a909920134557800515860264600804f077e28840328a96809f))) (q (q (ReplayFast.packedGroup 6 0xae00e80cb00c229e401182ad0226134426184cb09a60f3c004803b0e62035c0438bdf19b206042ca85970b3205ac015814d21ba10bc03784f5022d035e030852d030a0adc10c843a8013018453c82ad02261c6c5618009058e365c6c78565193d032e01180610116007453c8f0f05c60bdc03880931586002406182c918da318c2b28c0a8187376c65385651b9d0306337803104da11a480885f28047008c0028091807a2b2a011c061011600743058091004643ac049871d1e1e1b7c061402381220074305842300c229e403883550196008c2df85c1084610841cf8e771799008e8b080230e3a1b7c06040cb80e2024417380c388461084198806114f2309466782cd0185024e30590af0af5024600e84d10c16018404590af0af6021c01d812506aa036a042d09b073a080471b406b9a360a2c193401d81ae018453c800115a2105c04280f30126109468580d700ca2b440428093084a107c00e806b0122038414b80ca81c310940308a7900024432065c06114f20004568841700ca035c14591990d3a050c87880cb13b101ae0498425083e018453c8001082e319c14b919921e2070c035401d95a2018453c80d7010a024c2128001082e03cc0a28ad101ae0214049801d084a018453c8001082e3082048c06114f20ce444c401d95a21d6c351806114f20ce406b8065010a024c2128001082e03cc1708d3d0636266c63e800502ae041413e809119c21534270801c8127018453c8001082e31ac0658aae810b018453c800115a2105c06b80f300ca3b940308ef7010619dc53c800115a2105c06b80851bee386c19c81e90eb6266c70c814b028e3e7c217408580c229e400080af085601947728ef70cee02f4568841704560014209882d155e2b4400280610a2e038407289190c4a02146ee89e31586024c55140e591da1e8c70487e481c32b4428b806114f200040708919115223b416d82dd096e0ab413c8499230e2aea070cad10a2e018453c8001000a18940728ddd154a16e4562809313c902be0028aca80cb035c04480d715a203bc03280e100c229e4000841701ee109407680bd00c229e4000841717f601ac87780af001901ae00289df13b2279428b806b020503de0308a79000236546fb82c71bae0f3c1d983ad18560dec70940f3866209ca032c0d715a203bc0308a790002105c706806114f2000420b806481df018453c800115a2105c06b841d035503b6006805980b202bc0e140e186aa035c03080e1011103ae0308a79040e078a06bc06114f20004390401580ee070c007c015001d02260308a7901a6108c210808881a7018453c8075084a04ca067c2e91ec502fe24f8ebd09a9024e1cb85c101260aac78780bf213238d48c6848f057222d42b78e4081930fa41e740c787da0f3a060cb8d16d902e666785a3058e33f2059c941016502de850832a81673b940a240b19e1e0a4a052c7dd002e17dc03080b10b5e16fc89586c91232352420a86cb03a207b416b8f17014a353a058cb5700c2019c66782d305aa0b1c6128d4f19fa1ccc26983b9004502964a08cce813f182c8b04089999e353c16c8c2480f307442fb86130f86035c03c918922b6046c060895912c215f42c085b711562ee44848fa30b92138c24d88ff0a45021e30581b0810b16e44954061878a018201cc039159901f65d38ba10aca2d12034c17d02e1014e002805280c7005c0fb4061800a0efc029c017159500b6087802d177609d4663405180a6014412080ec80af1db4490405380a22f641288be280a32fb41208d72809b2d9459f856516d1012e01e8a64805b043c1348267178d009e5278ad10d4e2a8a00bc017000628f4013802d002e012a013c02d03ae005c0138b0907c23f340cb80b310fe2bfc20a834520de2a3406989ba805b2bac00bc017005a2a5c01387c503a22abc8ad846107c2065c53c899b0166034c551402d952e03ac4f14027809a011c7e2804d008e00b400b8027007a182c5748521061a065c48c81fd082a03bc1f89041157205cc3a1809b102d0136028802d009901460168050809b2bbc00b80270bf2431c7e4837d0b6e143c3938add0a4a2b8a016c02d060a014a016c03d005a005c013804d214e05cc6bc4053805a005c7a08b24805b00f40138017005a17e455188bb12490136590812115fd012e001804c804f012c1828027152e00f40018053137628f4590831d010a2bfa029c03d0b8200b402b85b71545009e54b804b002e2b4456a803d005a009c2fc862507c20472013c027135101361f0833a804f129457e89ef232216e40c8804d206a2bec0958f89004e05d4079404b807a014c2e0804b137a2c94576831d160216dc02bd0df04fe04aa025c0030096000c1384053800602dc5928a3f15da03ac503404b80962baa01ec017007242ec1e08ad71e822a5a01ccad5005300e400b8ac30b6217e401e862912321054014806280a3000c025c12915d900f64cd803d1586005c01c85b1218e409c56b403d9586005c01c85b100a22b0c00b8e2f12321054820804b02e60b0c5618e2f1236235401c8ad1149e00f4031833300e500f60b9821903860efc047803c80a32ed48638ad680972b0c00b8e791ec900f610c87ab02e60b0c0e180df00c200f43648d29199a21046a3403d8b622b442b28aa3149e14741544039952e2b0c45e80179442) (ReplayFast.packedGroup 6 0x42bc0318579036206e40be8e210bc2178c1de80cf22a5003e00585c100c2019c167836702fe018453c841f005e15e4224803f0e461b7c089400b8b820184033821906ce002c006c06114f20ad407180748017103404b841f059e01841e785c100ce0d9c3a38009043229e4040817f1fd243740988013007e15e43cc8d4f15aa1be43778a0b00f2296a004c35500c229e400080610016007c20f8009003a022c857800d09a20f3c043807d01a2035410c804721ba003c0f08eff03123fa2006c00d0012002c00e801f00c2022c857841f14f2093c4a081130dbe1c7433d808700f9003600f800b00c2002410c801d081a107c00680471026204436c8ef30cf6054c00c401f8016107c0308a79003e04c410c80090016018400e841f001a093c53c8105089a08f4326916315a20ccc5f68d9f04c637d200fc01f011e002400e80610432002c20f800d0031007e10c800b001200741278ee500c2107c006802c8033093c0308a7915a2009c883400d849e1a74364808f063a03c45c980508017018453c800100160184064400b849e01840a8800b054e00240758219085e005403083cf000a20b412b824c801700240758219085e093c030815100ca00141e7882d0d9209842e38f030a7a023c2d480948013008c813802b0016008c1b3824f00c200940068019001204bc0558f8f00be09ac20f8050801300ac1b38023004a0fa4030800b049e003410c80f50032002414381ef06ea01b4102801f006600a402486c7077a19cc2f081b100f9007e0a3801f00a100a6005802b004600941f4800d049e0064004869700c20d9c167821901ea00a414381ef06ea12d4102803302ba0af4024841f077a2d6403e85e1006a170442c4029814246ca004c21906ce018407a8357059e0a9c490841f0372070404081470f0e403401785791586184400480c28033018410282cf06ce2dc41268b5d0072028409a8780801b00941b3824f0432150c06880d5001a057400c805b21a23d8403e401986ce0034012802b00760142006c025004600ac0058367049e086403b808f1e2200e400c832900c229e462a800c8033034477f856101aa01dc024854306ce01841538b67083e00a43c383b7003100ee10c841f019a01f201ccb7107d20caa012c02b00160092015c00b06ce093c10c8061016629e200fc777028e2482005c02306ce093c10c8061075a00ac06f827b085e01f400582a70eee007c0ad815f016a00c606c8efe803f033402c400b86ce008c01580610432093c06f827b002a01f42e0855d003e0c4c1268b9b057e002c0cc8eff0496070c01d81568057008c1dd83b307720eb41678367049e0864030841f057e0b04014802b1dca00e40ae8543040a00c402689210ec20cb2026c31516ba1dfa018c24f006202841264039826a0c4c07f831b0f0a2c9c3c186710e46253c2b081928057107c1b3821900c242e40ab8313063600ac018c24f1282015a015c24f00c229e43bf869d026100a60dc80a2804b018453c821906ce183a011c2cf00a5007e10c824f002a2d72003c06100561094003801f17de1b7c2098a79026e029c035401f80c2022c00e8005003e3c3c03880930045007e0158061003e001c212813714f1007e03083cf003a018436f871d0056104c002882d003e3fc42cc809f000a008e01c80291595007e1dd802b00c21b7c38e867b1f220b9c1718007084a008c045801d0636013418a82a70546007c018860b0ae6021c374813f097633540ad80251315007e049801e809b018436f871d05c6008c00e809f0061007e002801e8063001418a801f854e0a8c02540078056104c011801d00c2001417b80070dbe0b9c43583bb17de003c4168ff1062a0a9c1518a4e801f167c2d2894e800f0bdc00e84d1099600ac212802300c2001c7c88bef0e3a196c007801d094a007c6828cbb1a0e34040608d08803f0074252806114f2015403782c719e6007c0268dc2803f0b1c132801f0182329200fc031018208cc00f8dd280df3314568875b198d015602a8d8d009a362a02ac2c71b9a372c026c75b15a1003e0158005001e011c416400f80c20f3c398803b05ee0074269802b084a008c048800e800f018404590af0db60074269802b084a0184045802305ee001c1e78091009a00ec398800f9c52253c0078048809b13440498ac3009a253c1da8413084a01fc04c8cfe809b2e445ca8b42800f01841e782f7003a13440158413084a008c0308a7900de024402a855d000e1cc456182c70099015636d801d0986134c04286d909a2132c03080bf015a078402a803b029e38a202ac01d00c229e40028ad106720cac19380e700aa016c0e1819312e6265c05d897e812301847a58a7880fb00f4009406f80c2022c857402b80c2022c8578023003a0184015806f09962b4403e80a717de1b7c6db8dd10ea6376203ec01d00de134426580530056032c01184a500c2377c568874f01221b7c03e871c8123371c6b38dcf1ba203046ea407d803a134426184d305ce0eec37491611586035c03e890b0be2187430f874480df014c0658023003a018453c800502261b7c17383bb17de1c7433d8ad100de182c048406f80de129406d80e11bda2e5c6f88df50be2030425d8df281c30b4c59c8c690be21d6c25d8c6481b72dac6b98d930be21d6c25d8d9080df2db459d82d31731)) (q (ReplayFast.packedGroup 5 0x1f5401e800f07da182c000882121ba43042cc870b002a0222000c013002e000c510800b0c3e1f5401e800f00022b440028007083a107c0418073014a09da002c60b002600140448045002a16fc26c400f83a217e405e800f03da16bc0de400d800628840e885f9007a005c00580130002068c05d888d09de039c48c8415208207b40b980bd018a0064006899a8033409c00e400d87da004c305809b1f521094410842302ae001c06980370019002e56b80031442004c000801900123914005401980062884009800103a200644cf8e47133900660018a2103a217e40cb8013000203140f68873082a39ec48c8f4903ea404c03d8ad901ce2af4553804f09062b4200bc0230151005616280b08027018453c400f858a0272006c2c50725002e4f289e7000642d2004c21900120d8c1cb800b059e0034009821900120d8c1cb800b059e003404682c300c2003c1f4842f002a0d948b4803b00bd0056004839706c6086400783e9085e023400582cf001a0b0c3b287770556010403e817d016e0afc0a7400f859e005a006c821001d002e0308a7901d20b3c002800906c60e5c10c843b00120e5c10c8363002a01840a18007003a02347e882c314f2104c4168ff1062a03ec005816902d606dc416400b8036064c1524009801a007c00c800b001242ec2fc800314d22834536837d00e61d4c7e4401f8032003400580090432018453c8017218600f45358073083e029200cc00500122992006c2cf0016003400e800b003208640308a79019a0d540038074801b01f4005801d06aa01841e782191aee187c005800900c229e43ea8151000e0054025855d0086182c0668049031617c400684a10062055a007c061018e10ba005c00906ae012c00580430a860d9c10c800f019a034400f8f612142057200fc00b0c160d5c1678009037206d477f802100d23dc40f08062801f002c30580430b82150c1ab82cf06ce002410c822702b601dc00781b90aee0084896805d00c60124869903b081a0ef2007c2190016089c03b854306ce056c021806114f20064307800d816a036481d400b80160d5c004804a8017002c1b3800f001a006610c806101bd003610c806114f20ad403a800d00be09aa007c00b04320d9c03080f50b820b3c007826b201a15e403080dd215d003e03082cf01ba388400585c102fa42fc0309177059e08641ab800914f2018c00783d3075a104c05c400f8b8208641bb817f009209ec1b3806101ea40340be814f059e0374050842f005e1efc3b8875f036245a42ed85df0bc200d41de8463207613da005c21906ce018407a85c106ae0b3c004800b001e403420680dd012e) (ReplayFast.packedGroup 1 0x15e004454d800d000200244f14001802e002c00c8013002e000c510800b0c3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26814 : (runProg 6 (evenMask 217) (s26814,get4 s26814 0) p26814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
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
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h60 h64 h78 h87 h90 h91 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4457 u26 26) u60 60) u90 90) u124 124)
  have u81 := (R (R (R (R Z4458 u26 26) u60 60) u90 90) u124 124)
  have u33 := (R (R (R (R Z4459 u26 26) u60 60) u90 90) u124 124)
  have u97 := (R (R (R (R Z4460 u26 26) u60 60) u90 90) u124 124)
  have u14 := (R (R (R (R (R Z5124 u26 26) u60 60) u78 78) u90 90) u124 124)
  have good : Claims4 f s26814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3232 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,(R (R Z5048 u60 60) u124 124),Z761,Z761⟩,⟨Z1630,Z6871,Z1630,Z1630⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7729 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z178,Z3463,Z178,Z178⟩,⟨Z1020,Z5473,Z1020,Z1020⟩,⟨Z1876,Z7068,Z1876,Z1876⟩,(R u113 Z2557 113)⟩,⟨⟨(R u87 Z334 87),Z3691,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1177 87),(R (R Z5815 u60 60) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2051,(R Z7333 u16 16),Z2051,Z2051⟩,Z2759⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4781 u60 60) u124 124),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u27 Z1365 27),Z6426,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2213 43),Z7448,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2889⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3299,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z824 u78 78),(R (R (R (R Z5244 u26 26) u60 60) u90 90) u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u94 Z1665 94),(R Z6928 u16 16),(R u94 Z1665 94),(R u94 Z1665 94)⟩,(R u109 (R u107 Z2421 107) 109)⟩,⟨⟨Z194,Z3519,Z194,Z194⟩,⟨Z1036,(R (R Z5619 u26 26) u90 90),Z1036,Z1036⟩,⟨(R u109 Z1925 109),Z7207,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2626⟩,⟨⟨Z366,Z3763,Z366,Z366⟩,⟨(R u87 Z1193 87),(R (R Z5869 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2069,(R Z7356 u16 16),Z2069,Z2069⟩,Z2784⟩,⟨⟨(R u107 Z556 107),(R (R Z4856 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6650 u64 64),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2234 107),Z7526,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z933 u81 81) u90 90),(R (R Z5314 u26 26) u90 90),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1770,Z6967,Z1770,Z1770⟩,(R u49 Z2491 49)⟩,⟨⟨(R u14 Z255 14),Z3589,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u87 Z1083 87),(R (R Z5639 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1976,(R Z7299 u16 16),Z1976,Z1976⟩,(R Z2675 u124 124)⟩,⟨⟨Z389,Z3820,Z389,Z389⟩,⟨(R Z1222 u23 23),Z6182,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2090,(R (R Z7387 u16 16) u64 64),Z2090,Z2090⟩,(R u87 Z2831 87)⟩,⟨⟨Z611,(R (R Z4934 u60 60) u124 124),Z611,Z611⟩,⟨(R u94 Z1549 94),(R Z6767 u16 16),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2272 107),Z7591,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3105⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨Z998,(R (R Z5405 u60 60) u124 124),Z998,Z998⟩,⟨(R u107 Z1828 107),(R Z7015 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2525 49)⟩,⟨⟨(R Z297 u78 78),Z3641,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1126 94),(R (R Z5735 u60 60) u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1996,(R Z7316 u16 16),Z1996,Z1996⟩,(R u113 Z2718 113)⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨Z1243,Z6318,Z1243,Z1243⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7413,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2872⟩,⟨⟨(R u109 Z663 109),(R (R Z4987 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u27 Z1584 27),Z6801,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2316 109),(R Z7642 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3237,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z775,(R (R Z5195 u26 26) u90 90),Z775,Z775⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6901 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),Z7755,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z182,Z3488,Z182,Z182⟩,⟨Z1024,(R (R Z5500 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1882,(R Z7173 u16 16),Z1882,Z1882⟩,(R u49 Z2576 49)⟩,⟨⟨Z341,Z3721,Z341,Z341⟩,⟨(R u87 Z1181 87),(R (R Z5835 u60 60) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2055,(R Z7338 u16 16),Z2055,Z2055⟩,Z2770⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4795,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u27 Z1385 27),Z6442,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2218 43),(R Z7467 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2893⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3306,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z829 u78 78),(R (R Z5265 u60 60) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1669,Z6934,Z1669,Z1669⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R u1 Z213 1),Z3528,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1040,(R (R Z5625 u26 26) u90 90),Z1040,Z1040⟩,⟨Z1953,Z7235,Z1953,Z1953⟩,(R Z2649 u60 60)⟩,⟨⟨(R Z377 u16 16),Z3769,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1197 87),Z5976,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2078,(R Z7360 u16 16),Z2078,Z2078⟩,Z2793⟩,⟨⟨(R Z587 u16 16),(R (R Z4873 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1490 u30 30),(R Z6715 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2239 107),Z7549,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨(R (R Z959 u17 17) u23 23),(R (R Z5346 u26 26) u90 90),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1777,Z6974,Z1777,Z1777⟩,(R u49 Z2499 49)⟩,⟨⟨Z263,Z3614,Z263,Z263⟩,⟨Z1098,(R (R Z5643 u26 26) u90 90),Z1098,Z1098⟩,⟨Z1984,(R Z7303 u16 16),Z1984,Z1984⟩,(R Z2679 u124 124)⟩,⟨⟨Z393,Z3830,Z393,Z393⟩,⟨Z1227,(R Z6236 u16 16),Z1227,Z1227⟩,⟨Z2094,(R (R Z7391 u16 16) u64 64),Z2094,Z2094⟩,Z2841⟩,⟨⟨Z615,(R (R Z4949 u60 60) u124 124),Z615,Z615⟩,⟨(R u94 (R Z1567 u90 90) 94),(R Z6775 u16 16),(R u94 (R Z1567 u90 90) 94),(R u94 (R Z1567 u90 90) 94)⟩,⟨(R u45 Z2299 45),(R Z7611 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨Z161,Z3415,Z161,Z161⟩,⟨Z1002,(R (R Z5412 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1849,(R Z7030 u64 64),Z1849,Z1849⟩,(R u49 Z2529 49)⟩,⟨⟨Z304,Z3668,Z304,Z304⟩,⟨Z1131,(R (R Z5747 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2017,(R Z7320 u16 16),Z2017,Z2017⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z437 65),Z3882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1253,Z6342,Z1253,Z1253⟩,⟨Z2178,Z7423,Z2178,Z2178⟩,Z2876⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5009 u60 60) u124 124),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u87 Z1600 87),Z6823,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2324 109),Z7647,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3260,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z810,(R (R Z5219 u60 60) u124 124),Z810,Z810⟩,⟨(R u94 Z1654 94),(R Z6919 u16 16),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R Z2381 u78 78),(R Z7811 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z186,Z3495,Z186,Z186⟩,⟨Z1028,(R (R Z5599 u26 26) u90 90),Z1028,Z1028⟩,⟨Z1887,(R Z7178 u16 16),Z1887,Z1887⟩,(R u49 Z2591 49)⟩,⟨⟨(R u87 Z346 87),Z3737,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1185 87),(R (R Z5847 u60 60) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2059,(R (R Z7342 u16 16) u64 64),Z2059,Z2059⟩,Z2776⟩,⟨⟨(R u43 Z519 43),(R (R Z4829 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1419 27),Z6466,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2225 43),(R Z7478 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3313 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z906 u17 17),(R (R Z5282 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1731,Z6942,Z1731,Z1731⟩,Z2480⟩,⟨⟨(R u65 Z227 65),Z3551,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1063 u17 17) u23 23),(R (R Z5630 u26 26) u90 90),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z1962,(R Z7256 u64 64),Z1962,Z1962⟩,(R Z2653 u60 60)⟩,⟨⟨Z381,Z3794,Z381,Z381⟩,⟨Z1201,Z6008,Z1201,Z1201⟩,⟨Z2082,(R Z7374 u16 16),Z2082,Z2082⟩,(R Z2809 u23 23)⟩,⟨⟨Z593,(R (R Z4886 u60 60) u124 124),Z593,Z593⟩,⟨(R u94 Z1496 94),Z6726,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2243 43),Z7568,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,(R (R Z5351 u26 26) u90 90),Z990,Z990⟩,⟨(R Z1781 u97 97),Z6982,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2508 113)⟩,⟨⟨Z277,Z3618,Z277,Z277⟩,⟨Z1105,(R (R (R (R Z5647 u26 26) u60 60) u90 90) u124 124),Z1105,Z1105⟩,⟨Z1988,(R Z7307 u16 16),Z1988,Z1988⟩,(R u49 Z2687 49)⟩,⟨⟨Z397,Z3854,Z397,Z397⟩,⟨(R u87 Z1232 87),(R Z6248 u16 16),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2099,(R (R Z7396 u16 16) u64 64),Z2099,Z2099⟩,Z2847⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4965,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z6781,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u45 Z2308 45),(R Z7622 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z165,Z3434,Z165,Z165⟩,⟨Z1006,(R (R Z5433 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1858,(R Z7053 u16 16),Z1858,Z1858⟩,(R u113 Z2549 113)⟩,⟨⟨Z315,Z3677,Z315,Z315⟩,⟨Z1137,(R (R Z5758 u60 60) u124 124),Z1137,Z1137⟩,⟨Z2032,(R Z7325 u16 16),Z2032,Z2032⟩,Z2745⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨(R (R (R Z1301 u81 81) u90 90) u91 91),Z6356,(R (R (R Z1301 u81 81) u90 90) u91 91),(R (R (R Z1301 u81 81) u90 90) u91 91)⟩,⟨Z2201,Z7430,Z2201,Z2201⟩,Z2880⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z5031,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u87 Z1607 87),Z6842,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2328 109),(R Z7672 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3292,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z820,(R (R Z5240 u26 26) u90 90),Z820,Z820⟩,⟨Z1658,(R Z6924 u16 16),Z1658,Z1658⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7839 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z190,Z3501,Z190,Z190⟩,⟨Z1032,(R (R Z5607 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u45 Z1892 45),(R Z7183 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2605 113)⟩,⟨⟨Z356,Z3759,Z356,Z356⟩,⟨(R u87 Z1189 87),(R (R Z5861 u60 60) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2064,(R Z7349 u16 16),Z2064,Z2064⟩,Z2780⟩,⟨⟨(R u107 Z542 107),(R (R Z4834 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1461 u90 90) u91 91) u124 124),(R Z6492 u64 64),(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R (R Z1461 u90 90) u91 91) u124 124)⟩,⟨(R u107 Z2229 107),Z7490,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3318,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,(R (R Z5304 u60 60) u124 124),Z922,Z922⟩,⟨(R Z1754 u33 33),Z6959,(R Z1754 u33 33),(R Z1754 u33 33)⟩,Z2484⟩,⟨⟨(R u65 Z239 65),Z3572,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R (R (R Z5635 u26 26) u60 60) u90 90) u124 124),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1969,(R Z7294 u16 16),Z1969,Z1969⟩,Z2666⟩,⟨⟨Z385,Z3813,Z385,Z385⟩,⟨Z1217,(R Z6098 u64 64),Z1217,Z1217⟩,⟨Z2086,(R Z7379 u16 16),Z2086,Z2086⟩,Z2821⟩,⟨⟨Z605,(R (R Z4898 u60 60) u124 124),Z605,Z605⟩,⟨(R u94 Z1500 94),Z6758,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2249 43),Z7578,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3380,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z994,(R (R Z5394 u60 60) u124 124),Z994,Z994⟩,⟨(R u43 Z1802 43),Z6995,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z292,Z3633,Z292,Z292⟩,⟨Z1114,(R (R Z5652 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1992,(R Z7312 u16 16),Z1992,Z1992⟩,(R u113 Z2708 113)⟩,⟨⟨Z402,Z3873,Z402,Z402⟩,⟨(R u87 Z1237 87),Z6296,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7408,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2856⟩,⟨⟨(R u45 Z634 45),(R (R Z4983 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1576,(R Z6792 u64 64),Z1576,Z1576⟩,⟨(R u45 Z2312 45),(R Z7631 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z173,Z3456,Z173,Z173⟩,⟨Z1016,(R (R (R (R Z5440 u26 26) u60 60) u90 90) u124 124),Z1016,Z1016⟩,⟨Z1866,(R Z7058 u16 16),Z1866,Z1866⟩,(R u113 Z2553 113)⟩,⟨⟨Z328,Z3683,Z328,Z328⟩,⟨(R u94 Z1141 94),Z5798,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2047,(R Z7329 u16 16),Z2047,Z2047⟩,Z2754⟩,⟨⟨(R u14 Z472 14),Z4746,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R (R Z1306 u81 81) u91 91),Z6406,(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,⟨Z2205,Z7440,Z2205,Z2205⟩,Z2884⟩,⟨⟨(R Z748 u16 16),(R (R Z5039 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1614,(R Z6862 u64 64),Z1614,Z1614⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7687 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u94 Z3203 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3234 u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z772,(R (R Z5051 u60 60) u124 124),Z772,Z772⟩,⟨(R (R Z1647 u30 30) u64 64),Z6872,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7742,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z179,Z3464,Z179,Z179⟩,⟨Z1021,Z5475,Z1021,Z1021⟩,⟨Z1877,Z7090,Z1877,Z1877⟩,(R u113 Z2558 113)⟩,⟨⟨Z335,Z3708,Z335,Z335⟩,⟨(R u87 Z1178 87),(R (R Z5825 u60 60) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2052,(R Z7335 u16 16),Z2052,Z2052⟩,Z2763⟩,⟨⟨(R Z507 u78 78),Z4792,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1371 27),Z6430,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2214 43),Z7449,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2890⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3300,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z826 u78 78),(R (R Z5245 u26 26) u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u94 Z1666 94),(R Z6930 u16 16),(R u94 Z1666 94),(R u94 Z1666 94)⟩,Z2435⟩,⟨⟨(R u1 Z195 1),Z3521,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1037,(R (R (R (R Z5622 u26 26) u60 60) u90 90) u124 124),Z1037,Z1037⟩,⟨(R Z1939 u97 97),Z7217,(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2628⟩,⟨⟨Z369,Z3764,Z369,Z369⟩,⟨(R u87 Z1194 87),(R (R Z5870 u60 60) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2072,(R Z7357 u16 16),Z2072,Z2072⟩,Z2785⟩,⟨⟨Z565,(R (R Z4865 u60 60) u124 124),Z565,Z565⟩,⟨Z1466,(R Z6700 u64 64),Z1466,Z1466⟩,⟨(R u107 Z2235 107),Z7527,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z2971 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3324,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z934 u81 81) u90 90),(R (R Z5324 u60 60) u124 124),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1772,(R Z6970 u64 64),Z1772,Z1772⟩,(R u49 Z2492 49)⟩,⟨⟨(R u14 Z258 14),Z3591,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1093 u81 81),(R (R (R (R Z5640 u26 26) u60 60) u90 90) u124 124),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1979,(R Z7300 u16 16),Z1979,Z1979⟩,(R Z2676 u124 124)⟩,⟨⟨Z390,Z3821,Z390,Z390⟩,⟨(R Z1223 u23 23),Z6186,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2091,(R Z7388 u16 16),Z2091,Z2091⟩,(R u87 Z2833 87)⟩,⟨⟨Z612,(R (R Z4939 u26 26) u90 90),Z612,Z612⟩,⟨(R u94 Z1554 94),(R Z6772 u16 16),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u107 Z2273 107),Z7592,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z158,Z3392,Z158,Z158⟩,⟨Z999,Z5408,Z999,Z999⟩,⟨(R Z1833 u97 97),(R Z7021 u64 64),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2526 49)⟩,⟨⟨(R Z298 u78 78),Z3652,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1128,Z5736,Z1128,Z1128⟩,⟨Z1999,(R Z7317 u16 16),Z1999,Z1999⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z414 1),Z3879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1244,Z6320,Z1244,Z1244⟩,⟨Z2155,Z7415,Z2155,Z2155⟩,Z2873⟩,⟨⟨(R u109 Z664 109),(R (R (R (R Z4988 u26 26) u60 60) u90 90) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u27 Z1585 27),(R Z6805 u64 64),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2317 109),Z7644,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3238,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z776,Z5200,Z776,Z776⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6916 u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R Z7758 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z183,Z3489,Z183,Z183⟩,⟨Z1025,(R (R Z5503 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1884,(R Z7174 u16 16),Z1884,Z1884⟩,(R u49 Z2579 49)⟩,⟨⟨(R u87 Z343 87),Z3722,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1182 87),(R (R Z5836 u60 60) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2056,(R Z7339 u16 16),Z2056,Z2056⟩,Z2772⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4796 u60 60) u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u27 Z1386 27),(R Z6446 u64 64),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u43 Z2222 43),Z7468,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3310,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z883,Z5267,Z883,Z883⟩,⟨Z1670,Z6935,Z1670,Z1670⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨(R u65 Z221 65),Z3545,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1041,(R (R Z5626 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1955,(R Z7237 u64 64),Z1955,Z1955⟩,(R Z2650 u60 60)⟩,⟨⟨(R Z378 u16 16),Z3773,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1198 87),Z5978,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2079,(R (R Z7361 u16 16) u64 64),Z2079,Z2079⟩,Z2795⟩,⟨⟨(R Z588 u16 16),(R (R Z4880 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u94 Z1493 94),Z6717,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2240 107),Z7558,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z981 87),(R (R Z5347 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1778 u97 97),Z6977,(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨(R u14 Z267 14),Z3615,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1099,(R (R (R (R Z5644 u26 26) u60 60) u90 90) u124 124),Z1099,Z1099⟩,⟨Z1985,(R Z7304 u16 16),Z1985,Z1985⟩,(R Z2680 u124 124)⟩,⟨⟨Z394,Z3842,Z394,Z394⟩,⟨(R u87 Z1229 87),(R Z6242 u16 16),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2095,(R Z7392 u16 16),Z2095,Z2095⟩,Z2843⟩,⟨⟨Z616,(R (R Z4953 u26 26) u90 90),Z616,Z616⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),(R Z6777 u16 16),(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u45 Z2300 45),Z7612,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z162,Z3417,Z162,Z162⟩,⟨Z1003,(R (R Z5415 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1850,(R Z7033 u64 64),Z1850,Z1850⟩,(R u49 Z2530 49)⟩,⟨⟨Z305,Z3671,Z305,Z305⟩,⟨(R u94 Z1132 94),(R (R Z5750 u60 60) u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2018,(R Z7321 u16 16),Z2018,Z2018⟩,Z2731⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R Z6346 u64 64),Z1254,Z1254⟩,⟨Z2195,Z7424,Z2195,Z2195⟩,Z2877⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5018 u60 60) u124 124),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1601,Z6824,Z1601,Z1601⟩,⟨(R u109 Z2325 109),Z7648,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u94 Z3191 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3261,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R Z5236 u26 26) u90 90),Z811,Z811⟩,⟨(R u94 Z1655 94),(R Z6920 u16 16),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7814 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z187,Z3496,Z187,Z187⟩,⟨Z1029,(R (R Z5601 u26 26) u90 90),Z1029,Z1029⟩,⟨Z1888,(R Z7180 u16 16),Z1888,Z1888⟩,(R u113 Z2602 113)⟩,⟨⟨Z348,Z3739,Z348,Z348⟩,⟨(R u87 Z1186 87),(R (R Z5851 u60 60) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,(R Z7343 u16 16),Z2060,Z2060⟩,Z2777⟩,⟨⟨(R u43 Z521 43),(R (R Z4830 u26 26) u90 90),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1421 27),Z6476,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2226 107),(R Z7482 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3315 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z907 u17 17) u26 26),(R (R Z5289 u60 60) u124 124),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨Z1742,(R Z6945 u64 64),Z1742,Z1742⟩,Z2481⟩,⟨⟨(R u65 Z231 65),Z3553,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1064 u17 17) u23 23),(R (R Z5631 u26 26) u90 90),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨Z1964,(R Z7271 u64 64),Z1964,Z1964⟩,(R Z2654 u60 60)⟩,⟨⟨Z382,Z3799,Z382,Z382⟩,⟨Z1214,Z6050,Z1214,Z1214⟩,⟨Z2083,(R (R Z7376 u16 16) u64 64),Z2083,Z2083⟩,(R Z2810 u23 23)⟩,⟨⟨Z594,Z4887,Z594,Z594⟩,⟨(R u94 Z1497 94),(R Z6732 u16 16),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2244 43),Z7570,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,(R (R Z5370 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1782 u97 97),Z6984,(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 Z2511 113)⟩,⟨⟨Z285,Z3619,Z285,Z285⟩,⟨Z1107,(R (R Z5649 u26 26) u90 90),Z1107,Z1107⟩,⟨Z1989,(R Z7308 u16 16),Z1989,Z1989⟩,(R u49 Z2688 49)⟩,⟨⟨Z398,Z3861,Z398,Z398⟩,⟨(R u87 Z1233 87),(R Z6261 u16 16),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2100,Z7399,Z2100,Z2100⟩,Z2850⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4980 u26 26) u90 90),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1572,Z6783,Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z7625,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z166,Z3451,Z166,Z166⟩,⟨Z1007,(R (R Z5435 u26 26) u90 90),Z1007,Z1007⟩,⟨Z1859,(R Z7054 u16 16),Z1859,Z1859⟩,(R u113 Z2550 113)⟩,⟨⟨Z318,Z3679,Z318,Z318⟩,⟨(R u94 Z1138 94),(R (R Z5771 u60 60) u124 124),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2043,(R Z7326 u16 16),Z2043,Z2043⟩,Z2748⟩,⟨⟨Z459,(R (R Z4738 u26 26) u90 90),Z459,Z459⟩,⟨(R (R (R Z1302 u81 81) u90 90) u91 91),Z6364,(R (R (R Z1302 u81 81) u90 90) u91 91),(R (R (R Z1302 u81 81) u90 90) u91 91)⟩,⟨Z2202,(R Z7433 u64 64),Z2202,Z2202⟩,Z2881⟩,⟨⟨Z724,Z5032,Z724,Z724⟩,⟨Z1608,Z6843,Z1608,Z1608⟩,⟨(R u45 Z2330 45),(R Z7677 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3293,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z821,(R (R Z5241 u26 26) u90 90),Z821,Z821⟩,⟨(R u94 Z1662 94),(R Z6925 u16 16),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7845 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z191,Z3505,Z191,Z191⟩,⟨Z1033,(R (R (R (R Z5614 u26 26) u60 60) u90 90) u124 124),Z1033,Z1033⟩,⟨(R Z1913 u33 33),(R Z7184 u16 16),(R Z1913 u33 33),(R Z1913 u33 33)⟩,(R u113 Z2614 113)⟩,⟨⟨Z359,Z3760,Z359,Z359⟩,⟨(R u87 Z1190 87),(R (R Z5863 u60 60) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2065,(R (R Z7352 u16 16) u64 64),Z2065,Z2065⟩,Z2781⟩,⟨⟨(R u107 Z545 107),(R (R (R (R Z4835 u26 26) u60 60) u90 90) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1462 u90 90) u91 91) u124 124),Z6552,(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124)⟩,⟨(R u107 Z2230 107),Z7502,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2952⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z930 u81 81) u90 90),(R (R Z5307 u60 60) u124 124),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1755 u33 33),Z6960,(R Z1755 u33 33),(R Z1755 u33 33)⟩,Z2485⟩,⟨⟨Z244,Z3575,Z244,Z244⟩,⟨(R u87 Z1070 87),(R (R Z5636 u26 26) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1972,(R Z7295 u16 16),Z1972,Z1972⟩,Z2667⟩,⟨⟨Z386,Z3816,Z386,Z386⟩,⟨Z1218,(R Z6100 u64 64),Z1218,Z1218⟩,⟨Z2087,(R Z7383 u16 16),Z2087,Z2087⟩,(R u87 Z2822 87)⟩,⟨⟨Z606,(R (R Z4901 u60 60) u124 124),Z606,Z606⟩,⟨(R u94 Z1501 94),(R Z6764 u16 16),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u43 Z2251 43),Z7580,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,Z5396,Z995,Z995⟩,⟨(R u107 Z1815 107),Z6997,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2522⟩,⟨⟨(R Z294 u78 78),Z3635,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1120 u30 30),(R (R Z5722 u60 60) u124 124),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z1993,(R Z7313 u16 16),Z1993,Z1993⟩,(R u113 Z2712 113)⟩,⟨⟨Z403,Z3874,Z403,Z403⟩,⟨Z1238,Z6298,Z1238,Z1238⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7410 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2859⟩,⟨⟨(R u109 Z657 109),(R (R Z4984 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1578 27),Z6794,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2313 109),(R Z7632 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3153⟩⟩,⟨⟨⟨Z174,Z3458,Z174,Z174⟩,⟨Z1017,(R (R Z5441 u26 26) u90 90),Z1017,Z1017⟩,⟨Z1869,(R Z7060 u16 16),Z1869,Z1869⟩,(R u113 Z2554 113)⟩,⟨⟨(R u87 Z329 87),Z3684,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1144,(R (R Z5799 u60 60) u124 124),Z1144,Z1144⟩,⟨Z2048,(R Z7330 u16 16),Z2048,Z2048⟩,Z2755⟩,⟨⟨(R Z483 u26 26),Z4747,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u27 Z1361 27),Z6410,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2206,(R Z7443 u64 64),Z2206,Z2206⟩,Z2885⟩,⟨⟨(R Z749 u16 16),Z5043,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1618 87),Z6863,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2334 45),Z7693,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u94 Z3204 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3235 u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z773,(R (R Z5054 u60 60) u124 124),Z773,Z773⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6873 u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),Z7744,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z180,Z3465,Z180,Z180⟩,⟨Z1022,Z5482,Z1022,Z1022⟩,⟨Z1879,Z7092,Z1879,Z1879⟩,Z2574⟩,⟨⟨(R u87 Z336 87),Z3716,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1179 87),(R (R Z5829 u60 60) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2053,(R Z7336 u16 16),Z2053,Z2053⟩,Z2764⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4793,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u27 Z1383 27),Z6434,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2216 43),(R Z7452 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2891⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3304,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z827 u78 78),(R (R Z5246 u26 26) u90 90),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u94 Z1667 94),(R (R Z6931 u16 16) u64 64),(R u94 Z1667 94),(R u94 Z1667 94)⟩,(R Z2456 u64 64)⟩,⟨⟨(R u1 Z200 1),Z3524,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1038,(R (R Z5623 u26 26) u90 90),Z1038,Z1038⟩,⟨Z1943,Z7222,Z1943,Z1943⟩,Z2640⟩,⟨⟨Z372,Z3765,Z372,Z372⟩,⟨(R u87 Z1195 87),(R (R Z5872 u60 60) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2076,(R Z7358 u16 16),Z2076,Z2076⟩,Z2786⟩,⟨⟨Z579,Z4868,Z579,Z579⟩,⟨Z1477,(R Z6708 u64 64),Z1477,Z1477⟩,⟨(R u107 Z2236 107),(R Z7545 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R (R Z5341 u26 26) u90 90),Z936,Z936⟩,⟨Z1774,Z6971,Z1774,Z1774⟩,(R u49 Z2495 49)⟩,⟨⟨(R u14 Z261 14),Z3595,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1095,(R (R Z5641 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1981,(R Z7301 u16 16),Z1981,Z1981⟩,Z2677⟩,⟨⟨Z391,Z3823,Z391,Z391⟩,⟨(R Z1224 u23 23),(R Z6230 u64 64),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2092,(R Z7389 u16 16),Z2092,Z2092⟩,Z2834⟩,⟨⟨Z613,Z4944,Z613,Z613⟩,⟨(R u94 Z1560 94),(R Z6773 u16 16),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u107 Z2275 107),Z7593,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨Z159,Z3395,Z159,Z159⟩,⟨Z1000,(R (R Z5409 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1837,(R Z7026 u64 64),Z1837,Z1837⟩,(R u49 Z2527 49)⟩,⟨⟨(R Z299 u78 78),Z3654,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1129 94),(R (R Z5740 u60 60) u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2006,(R Z7318 u16 16),Z2006,Z2006⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z423 1),Z3880,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1246,Z6322,Z1246,Z1246⟩,⟨Z2175,Z7419,Z2175,Z2175⟩,Z2874⟩,⟨⟨(R Z665 u78 78),(R (R Z4989 u26 26) u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1588,Z6812,Z1588,Z1588⟩,⟨(R u109 Z2322 109),Z7645,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3239,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z808,(R (R Z5205 u60 60) u124 124),Z808,Z808⟩,⟨(R u94 Z1652 94),(R Z6917 u16 16),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2361 109),(R Z7765 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z184,Z3491,Z184,Z184⟩,⟨Z1026,(R (R Z5506 u60 60) u124 124),Z1026,Z1026⟩,⟨Z1885,(R Z7175 u16 16),Z1885,Z1885⟩,(R u49 Z2587 49)⟩,⟨⟨Z344,Z3733,Z344,Z344⟩,⟨(R u87 Z1183 87),(R (R Z5840 u60 60) u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2057,(R Z7340 u16 16),Z2057,Z2057⟩,Z2773⟩,⟨⟨Z512,(R (R Z4800 u26 26) u90 90),Z512,Z512⟩,⟨Z1413,(R Z6448 u64 64),Z1413,Z1413⟩,⟨(R u43 Z2223 43),Z7469,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3311 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z904 u17 17) u26 26),(R (R Z5274 u60 60) u124 124),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨Z1671,Z6936,Z1671,Z1671⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨(R u65 Z225 65),Z3546,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1042,(R (R Z5627 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1956,Z7240,Z1956,Z1956⟩,Z2651⟩,⟨⟨(R Z379 u16 16),Z3774,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1199 87),Z5984,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2080,(R Z7371 u16 16),Z2080,Z2080⟩,Z2801⟩,⟨⟨(R Z590 u16 16),Z4884,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u94 Z1494 94),Z6719,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2241 107),(R Z7563 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z986 u81 81) u91 91),(R (R Z5348 u26 26) u90 90),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨(R Z1779 u97 97),Z6978,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2506 113)⟩,⟨⟨Z270,Z3616,Z270,Z270⟩,⟨Z1101,(R (R Z5645 u26 26) u90 90),Z1101,Z1101⟩,⟨Z1986,(R Z7305 u16 16),Z1986,Z1986⟩,Z2681⟩,⟨⟨Z395,Z3843,Z395,Z395⟩,⟨(R u87 Z1230 87),(R Z6244 u16 16),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2096,(R Z7393 u16 16),Z2096,Z2096⟩,Z2844⟩,⟨⟨Z617,Z4955,Z617,Z617⟩,⟨(R u94 (R Z1569 u78 78) 94),(R (R Z6778 u16 16) u64 64),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u45 Z2301 45),Z7613,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z163,Z3432,Z163,Z163⟩,⟨Z1004,(R (R Z5416 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1853,(R Z7036 u64 64),Z1853,Z1853⟩,(R u49 Z2531 49)⟩,⟨⟨Z307,Z3672,Z307,Z307⟩,⟨(R u94 Z1135 94),(R (R Z5751 u60 60) u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2020,(R Z7322 u16 16),Z2020,Z2020⟩,Z2734⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1267 27),(R Z6348 u64 64),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2199,Z7426,Z2199,Z2199⟩,Z2878⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z5023,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1602,(R Z6828 u64 64),Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R Z7651 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3262,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z812,(R (R Z5237 u26 26) u90 90),Z812,Z812⟩,⟨Z1656,(R Z6921 u16 16),Z1656,Z1656⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7831 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z188,Z3498,Z188,Z188⟩,⟨Z1030,(R (R Z5602 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1889,(R Z7181 u16 16),Z1889,Z1889⟩,(R u113 Z2603 113)⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,⟨(R u87 Z1187 87),(R (R Z5857 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2061,(R Z7347 u16 16),Z2061,Z2061⟩,Z2778⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4831 u26 26) u90 90),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1439 u26 26) u60 60),Z6486,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2227 107),(R Z7485 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3316 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z908 u17 17) u26 26),(R (R Z5295 u60 60) u124 124),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨Z1743,Z6947,Z1743,Z1743⟩,Z2482⟩,⟨⟨(R u65 Z232 65),Z3555,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5633 u26 26) u90 90),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1965,(R Z7291 u64 64),Z1965,Z1965⟩,Z2660⟩,⟨⟨Z383,Z3800,Z383,Z383⟩,⟨Z1215,Z6070,Z1215,Z1215⟩,⟨Z2084,(R Z7377 u16 16),Z2084,Z2084⟩,Z2815⟩,⟨⟨Z599,(R (R Z4891 u60 60) u124 124),Z599,Z599⟩,⟨(R u94 Z1498 94),Z6742,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2246 43),Z7574,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z5384,Z992,Z992⟩,⟨Z1784,Z6988,Z1784,Z1784⟩,(R u113 Z2512 113)⟩,⟨⟨Z286,Z3620,Z286,Z286⟩,⟨Z1108,(R (R (R (R Z5650 u26 26) u60 60) u90 90) u124 124),Z1108,Z1108⟩,⟨Z1990,(R Z7309 u16 16),Z1990,Z1990⟩,(R u49 Z2693 49)⟩,⟨⟨Z399,Z3866,Z399,Z399⟩,⟨(R u87 Z1235 87),(R Z6278 u16 16),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2101,Z7401,Z2101,Z2101⟩,Z2852⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4981 u26 26) u90 90),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u27 Z1573 27),Z6787,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2310 45),(R Z7626 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z167,Z3452,Z167,Z167⟩,⟨Z1008,(R (R Z5436 u26 26) u90 90),Z1008,Z1008⟩,⟨Z1862,(R Z7055 u16 16),Z1862,Z1862⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z321 u23 23),Z3680,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u94 Z1139 94),Z5790,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2044,(R Z7327 u16 16),Z2044,Z2044⟩,Z2749⟩,⟨⟨(R u14 Z460 14),Z4743,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),Z6384,(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R (R Z1304 u81 81) u90 90) u91 91)⟩,⟨Z2203,Z7434,Z2203,Z2203⟩,Z2882⟩,⟨⟨(R Z746 u16 16),(R (R Z5033 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1612 87),(R Z6847 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2331 45),(R Z7681 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3294,Z35,Z35⟩,⟨Z822,(R (R Z5242 u26 26) u90 90),Z822,Z822⟩,⟨(R u94 Z1663 94),(R Z6926 u16 16),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7850 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z192,Z3506,Z192,Z192⟩,⟨Z1034,(R (R Z5616 u26 26) u90 90),Z1034,Z1034⟩,⟨(R u109 Z1918 109),(R (R Z7187 u16 16) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2616 113)⟩,⟨⟨Z360,Z3761,Z360,Z360⟩,⟨(R u87 Z1191 87),(R (R Z5866 u60 60) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2066,(R Z7354 u16 16),Z2066,Z2066⟩,Z2782⟩,⟨⟨(R u107 Z547 107),(R (R Z4836 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),(R Z6566 u64 64),(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨(R u107 Z2232 107),Z7507,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2963⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z931 u81 81) u90 90),(R (R Z5310 u60 60) u124 124),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1756 u33 33),Z6961,(R Z1756 u33 33),(R Z1756 u33 33)⟩,Z2486⟩,⟨⟨Z247,Z3578,Z247,Z247⟩,⟨(R u87 Z1072 87),(R (R Z5637 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1973,(R Z7296 u16 16),Z1973,Z1973⟩,Z2670⟩,⟨⟨Z387,Z3817,Z387,Z387⟩,⟨Z1220,Z6118,Z1220,Z1220⟩,⟨Z2088,(R Z7384 u16 16),Z2088,Z2088⟩,(R u87 Z2823 87)⟩,⟨⟨Z607,(R (R Z4902 u60 60) u124 124),Z607,Z607⟩,⟨Z1518,(R Z6765 u16 16),Z1518,Z1518⟩,⟨(R u107 Z2269 107),Z7584,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3384,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z996,Z5399,Z996,Z996⟩,⟨(R u107 Z1818 107),(R Z7000 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2523 49)⟩,⟨⟨(R Z295 u78 78),Z3637,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1121 u30 30),Z5723,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1994,(R Z7314 u16 16),Z1994,Z1994⟩,(R u113 Z2713 113)⟩,⟨⟨Z404,Z3875,Z404,Z404⟩,⟨Z1241,Z6304,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7411,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2867⟩,⟨⟨(R u109 Z659 109),(R (R Z4985 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1579 27),Z6796,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2314 109),Z7633,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3158⟩⟩,⟨⟨⟨Z175,Z3460,Z175,Z175⟩,⟨Z1018,(R (R Z5442 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1873,(R Z7064 u16 16),Z1873,Z1873⟩,(R u113 Z2555 113)⟩,⟨⟨Z331,Z3688,Z331,Z331⟩,⟨(R u87 Z1175 87),(R (R Z5811 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2049,(R (R Z7331 u16 16) u64 64),Z2049,Z2049⟩,Z2756⟩,⟨⟨Z489,(R (R Z4748 u60 60) u124 124),Z489,Z489⟩,⟨(R u27 Z1362 27),Z6418,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2210 43),Z7445,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2886⟩,⟨⟨Z750,Z5046,Z750,Z750⟩,⟨(R Z1621 u91 91),Z6869,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7708,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3236 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z774,(R (R Z5055 u60 60) u124 124),Z774,Z774⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6885 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R Z7747 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z181,Z3467,Z181,Z181⟩,⟨Z1023,(R (R Z5485 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1880,(R Z7136 u64 64),Z1880,Z1880⟩,Z2575⟩,⟨⟨(R u87 Z340 87),Z3719,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1180 87),(R (R Z5832 u60 60) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2054,(R Z7337 u16 16),Z2054,Z2054⟩,Z2769⟩,⟨⟨(R Z509 u90 90),Z4794,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u27 Z1384 27),Z6438,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2217 43),Z7464,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2892⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3305,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z828,Z5258,Z828,Z828⟩,⟨Z1668,Z6933,Z1668,Z1668⟩,(R Z2457 u16 16)⟩,⟨⟨(R u1 Z206 1),Z3525,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1039,(R (R Z5624 u26 26) u90 90),Z1039,Z1039⟩,⟨Z1947,(R Z7226 u64 64),Z1947,Z1947⟩,Z2647⟩,⟨⟨(R Z375 u16 16),Z3767,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1196 87),Z5972,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2077,(R Z7359 u16 16),Z2077,Z2077⟩,Z2787⟩,⟨⟨(R Z586 u16 16),Z4870,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1489 u30 30),(R Z6710 u64 64),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2238 107),Z7547,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2989⟩⟩,⟨⟨⟨Z87,Z3327,Z87,Z87⟩,⟨(R u27 Z956 27),(R (R Z5344 u26 26) u90 90),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1775,Z6972,Z1775,Z1775⟩,(R u49 Z2496 49)⟩,⟨⟨(R u14 Z262 14),Z3613,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1096,(R (R Z5642 u26 26) u90 90),Z1096,Z1096⟩,⟨Z1982,(R Z7302 u16 16),Z1982,Z1982⟩,(R Z2678 u124 124)⟩,⟨⟨Z392,Z3825,Z392,Z392⟩,⟨(R Z1225 u23 23),(R Z6234 u16 16),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2093,(R Z7390 u16 16),Z2093,Z2093⟩,Z2840⟩,⟨⟨Z614,Z4946,Z614,Z614⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),(R Z6774 u16 16),(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨(R u107 Z2277 107),(R Z7596 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨Z160,Z3399,Z160,Z160⟩,⟨Z1001,Z5410,Z1001,Z1001⟩,⟨Z1841,Z7027,Z1841,Z1841⟩,(R u49 Z2528 49)⟩,⟨⟨Z300,Z3661,Z300,Z300⟩,⟨(R u94 Z1130 94),(R (R Z5744 u60 60) u124 124),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2015,(R (R Z7319 u16 16) u64 64),Z2015,Z2015⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1247,Z6332,Z1247,Z1247⟩,⟨Z2177,(R Z7422 u64 64),Z2177,Z2177⟩,Z2875⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z4990 u26 26) u90 90),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u27 Z1591 27),Z6819,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2323 109),Z7646,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3258,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,(R (R Z5209 u26 26) u90 90),Z809,Z809⟩,⟨(R u94 Z1653 94),(R Z6918 u16 16),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2363 109),(R Z7807 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z185,Z3493,Z185,Z185⟩,⟨Z1027,(R (R Z5507 u60 60) u124 124),Z1027,Z1027⟩,⟨Z1886,(R Z7176 u16 16),Z1886,Z1886⟩,(R u49 Z2588 49)⟩,⟨⟨(R u87 Z345 87),Z3735,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1184 87),(R (R Z5844 u60 60) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2058,(R Z7341 u16 16),Z2058,Z2058⟩,Z2774⟩,⟨⟨(R u43 Z516 43),(R (R Z4827 u26 26) u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u27 Z1418 27),Z6456,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2224 43),(R Z7473 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3312 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z905 u17 17) u26 26),Z5276,(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨Z1676,Z6938,Z1676,Z1676⟩,Z2479⟩,⟨⟨(R u65 Z226 65),Z3547,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1062,(R (R (R (R Z5629 u26 26) u60 60) u90 90) u124 124),Z1062,Z1062⟩,⟨Z1959,Z7249,Z1959,Z1959⟩,(R Z2652 u60 60)⟩,⟨⟨Z380,Z3793,Z380,Z380⟩,⟨(R u87 Z1200 87),Z6006,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2081,(R Z7373 u16 16),Z2081,Z2081⟩,Z2804⟩,⟨⟨(R Z591 u16 16),Z4885,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u94 Z1495 94),Z6725,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨Z2242,Z7567,Z2242,Z2242⟩,(R Z2997 u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R (R (R (R Z5349 u26 26) u60 60) u90 90) u124 124),Z989,Z989⟩,⟨(R Z1780 u97 97),(R Z6981 u64 64),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2507 113)⟩,⟨⟨Z276,Z3617,Z276,Z276⟩,⟨Z1102,(R (R Z5646 u26 26) u90 90),Z1102,Z1102⟩,⟨Z1987,(R (R Z7306 u16 16) u64 64),Z1987,Z1987⟩,(R u49 Z2682 49)⟩,⟨⟨Z396,Z3847,Z396,Z396⟩,⟨(R u87 Z1231 87),(R Z6246 u16 16),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2097,(R (R Z7394 u16 16) u64 64),Z2097,Z2097⟩,Z2846⟩,⟨⟨Z618,(R (R Z4963 u60 60) u124 124),Z618,Z618⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),Z6779,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u45 Z2306 45),(R Z7617 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨Z164,Z3433,Z164,Z164⟩,⟨Z1005,(R (R Z5432 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1856,(R Z7037 u16 16),Z1856,Z1856⟩,(R u49 Z2532 49)⟩,⟨⟨Z309,Z3675,Z309,Z309⟩,⟨(R u94 Z1136 94),Z5752,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2021,(R Z7324 u16 16),Z2021,Z2021⟩,Z2743⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1279 u17 17) u26 26),Z6350,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2200,Z7429,Z2200,Z2200⟩,Z2879⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z5026 u60 60) u124 124),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R u87 Z1606 87),Z6833,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2327 109),(R Z7666 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z813,(R (R Z5239 u26 26) u90 90),Z813,Z813⟩,⟨Z1657,(R Z6922 u16 16),Z1657,Z1657⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7836 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z189,Z3500,Z189,Z189⟩,⟨Z1031,(R (R (R (R Z5605 u26 26) u60 60) u90 90) u124 124),Z1031,Z1031⟩,⟨Z1890,(R Z7182 u16 16),Z1890,Z1890⟩,(R u113 Z2604 113)⟩,⟨⟨Z354,Z3758,Z354,Z354⟩,⟨(R u87 Z1188 87),(R (R Z5860 u60 60) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2063,(R Z7348 u16 16),Z2063,Z2063⟩,Z2779⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4833 u26 26) u90 90),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1456,(R Z6490 u64 64),Z1456,Z1456⟩,⟨(R u107 Z2228 107),(R Z7488 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,(R (R Z5300 u60 60) u124 124),Z921,Z921⟩,⟨Z1744,Z6954,Z1744,Z1744⟩,Z2483⟩,⟨⟨(R u65 Z237 65),Z3557,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1067 u17 17),(R (R Z5634 u26 26) u90 90),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1967,(R Z7293 u16 16),Z1967,Z1967⟩,Z2661⟩,⟨⟨Z384,Z3810,Z384,Z384⟩,⟨Z1216,Z6072,Z1216,Z1216⟩,⟨Z2085,(R Z7378 u16 16),Z2085,Z2085⟩,Z2818⟩,⟨⟨Z602,(R (R Z4895 u60 60) u124 124),Z602,Z602⟩,⟨(R u94 Z1499 94),(R Z6748 u16 16),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u43 Z2247 43),(R Z7577 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z5393,Z993,Z993⟩,⟨(R u43 Z1789 43),Z6993,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2515 113)⟩,⟨⟨Z289,Z3632,Z289,Z289⟩,⟨Z1111,(R (R (R (R Z5651 u26 26) u60 60) u90 90) u124 124),Z1111,Z1111⟩,⟨Z1991,(R Z7310 u16 16),Z1991,Z1991⟩,(R u49 Z2694 49)⟩,⟨⟨Z400,Z3868,Z400,Z400⟩,⟨(R u87 Z1236 87),(R (R Z6292 u16 16) u64 64),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7406,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2853⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z4982 u26 26) u90 90),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1575,Z6788,Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R Z7629 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z172,Z3455,Z172,Z172⟩,⟨Z1009,(R (R Z5439 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1863,(R Z7056 u16 16),Z1863,Z1863⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z323 u23 23),Z3682,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1140,Z5794,Z1140,Z1140⟩,⟨Z2046,(R Z7328 u16 16),Z2046,Z2046⟩,Z2750⟩,⟨⟨(R u14 Z470 14),Z4745,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R (R Z1305 u81 81) u90 90),Z6402,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2204,Z7436,Z2204,Z2204⟩,Z2883⟩,⟨⟨(R Z747 u16 16),Z5036,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1613 87),Z6857,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2332 45),(R Z7684 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3298,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z823,(R (R Z5243 u26 26) u90 90),Z823,Z823⟩,⟨(R u94 Z1664 94),(R Z6927 u16 16),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7852 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z193,Z3517,Z193,Z193⟩,⟨Z1035,(R (R Z5617 u26 26) u90 90),Z1035,Z1035⟩,⟨(R u109 Z1924 109),(R Z7201 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2617 113)⟩,⟨⟨Z365,Z3762,Z365,Z365⟩,⟨(R u87 Z1192 87),(R (R Z5867 u60 60) u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2067,(R Z7355 u16 16),Z2067,Z2067⟩,Z2783⟩,⟨⟨(R u107 Z551 107),(R (R Z4837 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z6568 u64 64),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u107 Z2233 107),(R Z7511 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z932 u81 81),(R (R Z5311 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1768,Z6963,Z1768,Z1768⟩,(R u49 Z2490 49)⟩,⟨⟨(R u14 Z249 14),Z3585,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u87 Z1082 87),(R (R Z5638 u26 26) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1975,(R Z7297 u16 16),Z1975,Z1975⟩,Z2673⟩,⟨⟨Z388,Z3818,Z388,Z388⟩,⟨Z1221,Z6174,Z1221,Z1221⟩,⟨Z2089,(R Z7385 u16 16),Z2089,Z2089⟩,(R u87 Z2828 87)⟩,⟨⟨Z608,(R (R Z4924 u26 26) u90 90),Z608,Z608⟩,⟨(R u94 Z1547 94),(R Z6766 u16 16),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u107 Z2270 107),Z7589,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3388,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,(R (R Z5400 u60 60) u124 124),Z997,Z997⟩,⟨(R u107 Z1819 107),Z7012,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2524 49)⟩,⟨⟨Z296,Z3639,Z296,Z296⟩,⟨(R u94 Z1123 94),(R (R Z5729 u60 60) u124 124),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1995,(R Z7315 u16 16),Z1995,Z1995⟩,(R u113 Z2714 113)⟩,⟨⟨Z405,Z3877,Z405,Z405⟩,⟨Z1242,Z6312,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7412,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2868⟩,⟨⟨(R u109 Z660 109),(R (R Z4986 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1582,Z6800,Z1582,Z1582⟩,⟨(R u109 Z2315 109),Z7639,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z176,Z3462,Z176,Z176⟩,⟨Z1019,(R (R Z5470 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1875,(R (R Z7067 u16 16) u64 64),Z1875,Z1875⟩,(R u113 Z2556 113)⟩,⟨⟨(R u87 Z332 87),Z3689,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1176 87),(R (R Z5814 u60 60) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2050,(R Z7332 u16 16),Z2050,Z2050⟩,Z2757⟩,⟨⟨Z500,(R (R Z4771 u26 26) u90 90),Z500,Z500⟩,⟨(R u27 Z1363 27),Z6422,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u43 Z2212 43),Z7447,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2888⟩,⟨⟨Z758,Z5047,Z758,Z758⟩,⟨Z1625,Z6870,Z1625,Z1625⟩,⟨(R u45 Z2337 45),(R Z7722 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26814 ok26814)
