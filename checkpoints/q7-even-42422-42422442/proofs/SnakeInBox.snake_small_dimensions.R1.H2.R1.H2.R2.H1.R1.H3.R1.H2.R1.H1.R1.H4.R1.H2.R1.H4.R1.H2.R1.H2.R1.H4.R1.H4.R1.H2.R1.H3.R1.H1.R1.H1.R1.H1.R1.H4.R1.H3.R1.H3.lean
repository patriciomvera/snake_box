import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s22186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335324) (lf 57349) (lf 57349)) (node (lf 126455045701766) (lf 918821190502973470) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724066449) (lf 6272631652368769122316) (lf 114912724066449) (lf 114912724066449)) (lf 62129454063665)) (node (node (lf 13490004101) (lf 1144021520219095098) (lf 13490004101) (lf 13490004101)) (node (lf 1369129474381414416) (lf 14228062292) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 679963) (lf 1044925284241702948) (lf 679963) (lf 679963)) (lf 16980599019)) (node (node (lf 9346855575561) (lf 1080950779503951896) (lf 9346855575561) (lf 9346855575561)) (node (lf 69823350956063) (lf 950349690724188172) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990887) (lf 114360618450986) (lf 1990887) (lf 1990887)) (lf 3473695)) (node (node (lf 1261056275853262868) (lf 16107044892) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1679437) (lf 14966833214) (lf 1679437) (lf 1679437)) (lf 16846282987) (lf 3514795))) (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (node (lf 1044931881714614408) (lf 138550008840236) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 64327135043605) (lf 8707655913298387664908) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919390896)) (node (node (lf 1155085) (lf 954875284275494988) (lf 1155085) (lf 1155085)) (node (lf 2007219) (lf 123151745286198) (lf 2007219) (lf 2007219)) (node (lf 2056347) (lf 1044939577892864062) (lf 2056347) (lf 2056347)) (lf 1139548161054703836)) (node (node (lf 88520417992841) (lf 102258474139672) (lf 88520417992841) (lf 88520417992841)) (node (lf 1663171) (lf 950363984509779982) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 127555160834096) (lf 6778560549) (lf 6778560549)) (lf 3211569)) (node (node (lf 1946329101) (lf 102262634922012) (lf 1946329101) (lf 1946329101)) (node (lf 121510062301325) (lf 720654014831771656) (lf 121510062301325) (lf 121510062301325)) (lf 139104396091627) (lf 3408241))) (node (node (node (lf 9463472261) (lf 1638435) (lf 9463472261) (lf 9463472261)) (node (lf 3020251173) (lf 113262180548666) (lf 3020251173) (lf 3020251173)) (node (lf 581655) (lf 792721504877281294) (lf 581655) (lf 581655)) (lf 13724936103172250681444)) (node (node (lf 95117487743115) (lf 1080943082922541072) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959840811) (lf 139651399532608) (lf 3959840811) (lf 3959840811)) (node (lf 16980353237) (lf 7674611236765148987428) (lf 16980353237) (lf 16980353237)) (lf 3260675)) (node (node (lf 6493974569610265067656) (lf 123158724870168) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8412670172895966150788) (lf 1728672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 8781695128555888640080) (lf 6912794663) (lf 6912794663)) (lf 3473729)) (node (node (lf 8191210140627843104910) (lf 138551887888412) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 100949364644900102929465358) (lf 90169080578056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9298240007368016167116) (lf 3219847))) (node (node (node (lf 9597689991) (lf 17047249022) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 13691846732) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510288981) (lf 104463134605326) (lf 6510288981) (lf 6510288981)) (lf 139654554599654)) (node (node (lf 43432789811215) (lf 927820693310537744) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389091373) (lf 131949449314368) (lf 8389091373) (lf 8389091373)) (node (lf 1585320401457315920) (lf 129753378816036) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457297)) (node (node (lf 46731190509573) (lf 954849988058529820) (lf 46731190509573) (lf 46731190509573)) (node (lf 8560262142083443769540) (lf 1098994318696153126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257865) (lf 3539279)) (node (node (lf 1466531) (lf 1144052852273938460) (lf 1466531) (lf 1466531)) (node (lf 62127843434513) (lf 6051171644292049518604) (lf 62127843434513) (lf 62127843434513)) (lf 9372026984762366017742) (lf 107212047908880)))) (node (node (node (node (lf 548871) (lf 107214866432028) (lf 548871) (lf 548871)) (node (lf 15637815463) (lf 1134993975837982750) (lf 15637815463) (lf 15637815463)) (node (lf 132506252353737) (lf 8560027917512914272268) (lf 132506252353737) (lf 132506252353737)) (lf 13577312604388730732592)) (node (node (lf 1006739467) (lf 116553870213155) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 15033368672) (lf 16174686381) (lf 16174686381)) (node (lf 104576584825608356753915930) (lf 855775199403425830) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816699)) (node (node (lf 44531361898505) (lf 442392) (lf 44531361898505) (lf 44531361898505)) (node (lf 69823216672799) (lf 950357387305697292) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 134151828045866) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 2080612379) (lf 4295409692) (lf 2080612379) (lf 2080612379)) (node (lf 59928551661581) (lf 1062977070374420584) (lf 59928551661581) (lf 59928551661581)) (lf 15772246187) (lf 3228003))) (node (node (node (lf 7158066364012550996100) (lf 442403) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 524342) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510330671253) (lf 104463000387596) (lf 121510330671253) (lf 121510330671253)) (lf 8255332403)) (node (node (lf 42334217674763) (lf 9663873040) (lf 42334217674763) (lf 42334217674763)) (node (lf 2007205) (lf 1008908577555349562) (lf 2007205) (lf 2007205)) (node (lf 6510321741) (lf 1062963872007028816) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902398014)) (node (node (lf 114909770817679) (lf 138546787041304) (lf 114909770817679) (lf 114909770817679)) (node (lf 97926681115943859833552900) (lf 950356288330924052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 134152230699056) (lf 16443613413) (lf 16443613413)) (lf 3227955)) (node (node (lf 10551960982613777399830) (lf 116553870213148) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 130305886822541) (lf 6493893499862860808200) (lf 130305886822541) (lf 130305886822541)) (lf 139104127639725) (lf 3506545))) (node (node (node (lf 10000375941) (lf 13826023502) (lf 10000375941) (lf 10000375941)) (node (lf 7315234859) (lf 12483231802) (lf 7315234859) (lf 7315234859)) (node (lf 1827033) (lf 6125057700878335901710) (lf 1827033) (lf 1827033)) (lf 16443662549)) (node (node (lf 112709673787525) (lf 102264245534736) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816351084699) (lf 1080976068271767616) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 7674638258362913259556) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 7674638256168252850312) (lf 116556286296088) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 13893181639) (lf 950356289404665892) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 130855843250256) (lf 16577847527) (lf 16577847527)) (lf 3178821)) (node (node (lf 10805821584) (lf 1008918473160097820) (lf 10805821584) (lf 10805821584)) (node (lf 131405532717199) (lf 7231916385199915925512) (lf 131405532717199) (lf 131405532717199)) (lf 9298226494919463764140) (lf 3416479))) (node (node (node (lf 11208417415) (lf 13423370294) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 17047289982) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510288921) (lf 936836693356052500) (lf 6510288921) (lf 6510288921)) (lf 1693419988264583256)) (node (node (lf 113809185431691) (lf 1134986279256588304) (lf 113809185431691) (lf 113809185431691)) (node (lf 8389140509) (lf 1080976074177642572) (lf 8389140509) (lf 8389140509)) (node (lf 8302034753247350751392) (lf 8781713119864653971494) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375385)) (node (node (lf 116558232961156) (lf 837764092583575580) (lf 116558232961156) (lf 116558232961156)) (node (lf 8560262142083443769480) (lf 950357389721616432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175145161) (lf 3539285)) (node (node (lf 10773348923200854310916) (lf 10603724830) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192721) (lf 8781289767206029213708) (lf 62128917192721) (lf 62128917192721)) (lf 1144046262788341966) (lf 1597464)))) (node (node (node (node (lf 1138821) (lf 112163272884252) (lf 1138821) (lf 1138821)) (node (lf 15637815461) (lf 102266124582956) (lf 15637815461) (lf 15637815461)) (node (lf 8855446076609906966672) (lf 91268860657676) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507192074417)) (node (node (lf 11476770955) (lf 131952334995520) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 139654083887216) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 1071950180540858410) (lf 1810587) (lf 1810587)) (lf 8389615733)) (node (node (lf 44533509398541) (lf 13690830872) (lf 44533509398541) (lf 44533509398541)) (node (lf 139650796044446) (lf 1062965519932293132) (lf 139650796044446) (lf 139650796044446)) (node (lf 7315726437) (lf 107763951239216) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 2080595987) (lf 131948911968284) (lf 2080595987) (lf 2080595987)) (node (lf 100344827939109294114947084) (lf 15973638254) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727060930637) (lf 3309929))) (node (node (node (lf 2483101701) (lf 12482723875) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578930204834) (lf 14227767350) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9002984002601856041108) (lf 8781587004781436207116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846315699)) (node (node (lf 42334217707533) (lf 1143993478645219344) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437260579116744491030) (lf 1008916280176803898) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241820701) (lf 15570567272) (lf 6241820701) (lf 6241820701)) (lf 140204310388927)) (node (node (lf 114908697043081) (lf 1008908577555300376) (lf 114908697043081) (lf 114908697043081)) (node (lf 125908377215173) (lf 116009618112550) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 127556100358206) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 105014166282395) (lf 138546787123228) (lf 105014166282395) (lf 105014166282395)) (node (lf 8707800064226900869260) (lf 792721504474628104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057823917) (lf 3375481))) (node (node (node (lf 13221666949) (lf 16107044899) (lf 13221666949) (lf 13221666949)) (node (lf 3288702989) (lf 13690830912) (lf 3288702989) (lf 3288702989)) (node (lf 1728711) (lf 90169483231246) (lf 1728711) (lf 1728711)) (lf 16443547861)) (node (node (lf 918813498284261508) (lf 116557896908816) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1126004372998078618) (lf 954876376337989696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827023) (lf 104464611000356) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 10134659219) (lf 1144046255204073496) (lf 10134659219) (lf 10134659219)) (node (lf 13893165191) (lf 1004417077119418404) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 130857453863016) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 15033704592) (lf 1008922871206674460) (lf 15033704592) (lf 15033704592)) (node (lf 8781650092566125265038) (lf 96766150443016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13503584176538450182222) (lf 3408255))) (node (node (node (lf 13745036271623) (lf 139646432886819) (lf 13745036271623) (lf 13745036271623)) (node (lf 1062946280693907620) (lf 131955086458956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101272265) (lf 96766955749396) (lf 15101272265) (lf 15101272265)) (lf 8523849851)) (node (node (lf 113810124955787) (lf 4295196696) (lf 113810124955787) (lf 113810124955787)) (node (lf 1423205655862673436) (lf 116009215262728) (lf 1423205655862673436) (lf 1423205655862673436)) (node (lf 876645) (lf 8707655929791062081578) (lf 876645) (lf 876645)) (lf 3490073)) (node (node (lf 1677910023) (lf 442396) (lf 1677910023) (lf 1677910023)) (node (lf 7181279307) (lf 1071972721602969648) (lf 7181279307) (lf 7181279307)) (lf 7315742763) (lf 3359067)) (node (node (lf 1351813) (lf 10604183582) (lf 1351813) (lf 1351813)) (node (lf 123709085573321) (lf 747685508469276684) (lf 123709085573321) (lf 123709085573321)) (lf 62129856946257) (lf 112163272884248)))) (node (node (node (node (lf 1138823) (lf 131954482479132) (lf 1138823) (lf 1138823)) (node (lf 1450121) (lf 116559775957036) (lf 1450121) (lf 1450121)) (node (lf 1728707) (lf 9002776796880513089548) (lf 1728707) (lf 1728707)) (lf 132507057660081)) (node (node (lf 13624270987) (lf 139646432968739) (lf 13624270987) (lf 13624270987)) (node (lf 16308986035) (lf 102258876825654) (lf 16308986035) (lf 16308986035)) (node (lf 2056403) (lf 1062946279820984368) (lf 2056403) (lf 2056403)) (lf 139104664527069)) (node (node (lf 79724190736521) (lf 16107044888) (lf 79724190736521) (lf 79724190736521)) (node (lf 565315) (lf 14966423564) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 9002947953457562779696) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 12550660251) (lf 918836583665713180) (lf 12550660251) (lf 12550660251)) (node (lf 112713566560397) (lf 6272523563778688778248) (lf 112713566560397) (lf 112713566560397)) (lf 110016382146554406048989228) (lf 3342701))) (node (node (node (lf 4630618117) (lf 524323) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 16912449590) (lf 1417261) (lf 1417261)) (node (lf 729111) (lf 129751768203276) (lf 729111) (lf 729111)) (lf 66528306159701)) (node (node (lf 81000834017446539126980612) (lf 918813493921284112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503480342) (lf 116561655005248) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305045) (lf 16375873652) (lf 15101305045) (lf 15101305045)) (lf 1148553160883421374)) (node (node (lf 97317584773257) (lf 123151745286168) (lf 97317584773257) (lf 97317584773257)) (node (lf 8412670172896167502018) (lf 127557510103144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 8781713136357328388164) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 105014032031887) (lf 116561655005212) (lf 105014032031887) (lf 105014032031887)) (node (lf 61028197556295) (lf 6125057697579801018376) (lf 61028197556295) (lf 61028197556295)) (lf 139104127590605) (lf 3473785))) (node (node (node (lf 2617319431) (lf 16912449571) (lf 2617319431) (lf 2617319431)) (node (lf 7315234853) (lf 16107044928) (lf 7315234853) (lf 7315234853)) (node (lf 2023623) (lf 8560081961807954444302) (lf 2023623) (lf 2023623)) (lf 8121147447)) (node (node (lf 918828891648401540) (lf 139647641436176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362559533) (lf 1080980466318344256) (lf 4362559533) (lf 4362559533)) (node (lf 12986944728738600517712) (lf 8781587017975575740452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260685)) (node (node (lf 1220629) (lf 86865713807388) (lf 1220629) (lf 1220629)) (node (lf 119311039013061) (lf 1098994318561935396) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642341) (lf 134156391448686) (lf 66528037642341) (lf 66528037642341)) (lf 3440973)) (node (node (lf 417827) (lf 1080987063388209180) (lf 417827) (lf 417827)) (node (lf 62127843434573) (lf 8781695088973470040072) (lf 62127843434573) (lf 62127843434573)) (lf 132507192058063) (lf 10939924496))) (node (node (node (lf 9731907719) (lf 954870335869190202) (lf 9731907719) (lf 9731907719)) (node (lf 1450033) (lf 123159127523406) (lf 1450033) (lf 1450033)) (node (lf 1007709) (lf 765702107344224292) (lf 1007709) (lf 1007709)) (lf 8523833403)) (node (node (lf 927828394321764490) (lf 10603446296) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35738356244511) (lf 14161084424) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990885) (lf 104465013653546) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 10671546515) (lf 13690830876) (lf 10671546515) (lf 10671546515)) (node (lf 13758980235) (lf 950367286265937982) (lf 13758980235) (lf 13758980235)) (lf 16040960235) (lf 3375457)) (node (node (lf 1368103) (lf 837756396404949022) (lf 1368103) (lf 1368103)) (node (lf 123709085573265) (lf 1071944681640542220) (lf 123709085573265) (lf 123709085573265)) (lf 62129856716849) (lf 138551552344088))))) (node (node (node (node (node (lf 90117) (lf 548892) (lf 90117) (lf 90117)) (node (lf 11879637157) (lf 927828389891932190) (lf 11879637157) (lf 11879637157)) (node (lf 132506252353741) (lf 6493992581253686394892) (lf 132506252353741) (lf 132506252353741)) (lf 13577312605488510992464)) (node (node (lf 13490069641) (lf 13423370304) (lf 13490069641) (lf 13490069641)) (node (lf 1369155862660481040) (lf 138552693194836) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1007691) (lf 1062939682751217700) (lf 1007691) (lf 1007691)) (lf 16980598971)) (node (node (lf 26939175854093) (lf 1134993975837704216) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638576148511) (lf 1004392886252634124) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892547) (lf 127554758180906) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 1261056275853262856) (lf 983068) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 42336231399437) (lf 14161576004) (lf 42336231399437) (lf 42336231399437)) (lf 16040943819) (lf 3539297))) (node (node (node (lf 1335435) (lf 10603749406) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 139649520484396) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 8781442889593360089100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1085498367650955440)) (node (node (lf 15944059559947) (lf 1144026468625399884) (lf 15944059559947) (lf 15944059559947)) (node (lf 12013838485) (lf 8053588022) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956932425629850) (lf 1071961175657136190) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139104597410012)) (node (node (lf 97316511015049) (lf 4295409688) (lf 97316511015049) (lf 97316511015049)) (node (lf 1613893) (lf 1062965520066510862) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 8781713125362212110384) (lf 15906709733) (lf 15906709733)) (lf 3244337)) (node (node (lf 10478164980977407000588) (lf 1135009369000722460) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 130306155323533) (lf 6051171642093026263048) (lf 130306155323533) (lf 130306155323533)) (lf 132507057873101) (lf 3441009))) (node (node (node (lf 10000343173) (lf 1638467) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 116560715481146) (lf 24741897609229) (lf 24741897609229)) (node (lf 974871) (lf 855771899660582926) (lf 974871) (lf 974871)) (lf 13724936101522781798484)) (node (node (lf 112709673787531) (lf 86871082516496) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015911276715) (lf 927853678659469376) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353229) (lf 8707628904894762926116) (lf 16980353229) (lf 16980353229)) (lf 3285391)) (node (node (lf 7674566190327676371080) (lf 131954818023448) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1630279) (lf 1826976) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 127557308317776) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 8191210140627843072142) (lf 139651399532572) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100949364644900102929432590) (lf 6494001586253917896712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9298240007368016167084) (lf 3277179))) (node (node (node (lf 10134610055) (lf 102265520603190) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 14228717652) (lf 130303739125925) (lf 130303739125925)) (node (lf 8120901717) (lf 8781532962685419290638) (lf 8120901717) (lf 8120901717)) (lf 66528440393833)) (node (node (lf 9961376916589078724614) (lf 1008885487811166224) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8389091357) (lf 1144046255204073536) (lf 8389091357) (lf 8389091357)) (node (lf 123709890896033) (lf 130852890460196) (lf 123709890896033) (lf 123709890896033)) (lf 3490065)) (node (node (lf 10182981046450943836164) (lf 1008893184392282140) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7969930299079227113608) (lf 14161330214) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789388489) (lf 3375445)) (node (node (lf 1351717) (lf 94568603549726) (lf 1351717) (lf 1351717)) (node (lf 62128917192781) (lf 6124958620587021942796) (lf 62128917192781) (lf 62128917192781)) (lf 1144046262788374758) (lf 13086457880)))) (node (node (node (node (lf 155659) (lf 13086752796) (lf 155659) (lf 155659)) (node (lf 1908903) (lf 1144001175226941470) (lf 1908903) (lf 1908903)) (node (lf 123709085524113) (lf 8707601870102859120652) (lf 123709085524113) (lf 123709085524113)) (lf 132507192107241)) (node (node (lf 2885787659) (lf 116553870237760) (lf 2885787659) (lf 2885787659)) (node (lf 132503030833297) (lf 138553498501216) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810643) (lf 11141382182) (lf 1810643) (lf 1810643)) (lf 16846315707)) (node (node (lf 44533509398543) (lf 12482723864) (lf 44533509398543) (lf 44533509398543)) (node (lf 140200551866527) (lf 950367282910494732) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925283) (lf 7674647272159237783600) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 1946378259) (lf 13422215196) (lf 1946378259) (lf 1946378259)) (node (lf 100344827939109294114947140) (lf 1099005866588143720) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9224444023324234301610) (lf 3342691))) (node (node (node (lf 1089541) (lf 1335350) (lf 1089541) (lf 1089541)) (node (lf 102815948431499) (lf 1638454) (lf 102815948431499) (lf 102815948431499)) (node (lf 9003002018649834406084) (lf 8707745985290935238668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846332147)) (node (node (lf 15944059559941) (lf 918813493921251344) (lf 15944059559941) (lf 15944059559941)) (node (lf 2007189) (lf 1080966172667019322) (lf 2007189) (lf 2007189)) (node (lf 8389402717) (lf 1071971071261786192) (lf 8389402717) (lf 8389402717)) (lf 14093884496544365527102)) (node (node (lf 114910844559503) (lf 139646432886808) (lf 114910844559503) (lf 114910844559503)) (node (lf 117111747322053) (lf 14161182740) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 104465550524466) (lf 15906676933) (lf 15906676933)) (lf 3277107)) (node (node (lf 10551960982613777399822) (lf 123151745286172) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130306960629901) (lf 8781289765007005958152) (lf 130306960629901) (lf 130306960629901)) (lf 130307900154029) (lf 3178869))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 138550948364346) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777863) (lf 6493992582353198022670) (lf 1777863) (lf 1777863)) (lf 139104664461525)) (node (node (lf 112711552868493) (lf 9664200720) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001260109995) (lf 112158239719488) (lf 138001260109995) (lf 138001260109995)) (node (lf 1040479) (lf 8707655926492527198244) (lf 1040479) (lf 1040479)) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 1080987063388209176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15503794375) (lf 1004399484933111844) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 134154378182736) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 123156108132496) (lf 1080976068271767580) (lf 123156108132496) (lf 123156108132496)) (node (lf 8781650092566125297862) (lf 7674638242969750470664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298240007367613317292) (lf 3473789))) (node (node (node (lf 13356032135) (lf 112163272884278) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 113263388508236) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120901657) (lf 10738630676) (lf 8120901657) (lf 8120901657)) (lf 1693419988264484952)) (node (node (lf 87420906365063) (lf 1143993478645547024) (lf 87420906365063) (lf 87420906365063)) (node (lf 8388976669) (lf 1008922878186094676) (lf 8388976669) (lf 8388976669)) (node (lf 1013431976714764448) (lf 130853024677926) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408153)) (node (node (lf 1237015) (lf 109962705862684) (lf 1237015) (lf 1237015)) (node (lf 8560262142083443753096) (lf 950367285326413872) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1080992019110461640) (lf 3359063)) (node (node (lf 1315106069256880132) (lf 116558836432926) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 123709085573325) (lf 78074720927756) (lf 123709085573325) (lf 123709085573325)) (lf 1144045712696983758) (lf 13086670872)))) (node (node (node (node (lf 1204357) (lf 116559171977244) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 11543248940) (lf 1351817) (lf 1351817)) (node (lf 8855446076609772716176) (lf 6494019602851450667020) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 132507191877809)) (node (node (lf 13624254603) (lf 131954482479168) (lf 13624254603) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 16912449656) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2056415) (lf 11409817642) (lf 2056415) (lf 2056415)) (lf 8389566573)) (node (node (lf 44533509398537) (lf 13825064984) (lf 44533509398537) (lf 44533509398537)) (node (lf 17047216286) (lf 1071972719187050508) (lf 17047216286) (lf 17047216286)) (node (lf 7852597349) (lf 8560226095687728234544) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 3959676955) (lf 139646432886812) (lf 3959676955) (lf 3959676955)) (node (lf 100344827939107644646129676) (lf 5239505895649074839560) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 68727060930605) (lf 3342697))) (node (node (node (lf 4630585349) (lf 12483584058) (lf 4630585349) (lf 4630585349)) (node (lf 1053936882281627786) (lf 15033172022) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9003002017000365523092) (lf 114358605185036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056519836713138)) (node (node (lf 42334217805837) (lf 9663905808) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578662) (lf 1144024268998164538) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8389369933) (lf 1071986464424575084) (lf 8389369933) (lf 8389369933)) (lf 1148555360443678942)) (node (node (lf 97317584773261) (lf 1080966172666970136) (lf 97317584773261) (lf 97317584773261)) (node (lf 117111478853765) (lf 116010289201200) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 129755123646526) (lf 15369543845) (lf 15369543845)) (lf 3506487)) (node (node (lf 88521357582479) (lf 139646432968732) (lf 88521357582479) (lf 88521357582479)) (node (lf 8707854109071898132620) (lf 855771899257929736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104396091597) (lf 3408249))) (node (node (node (lf 13221798021) (lf 16107044931) (lf 13221798021) (lf 13221798021)) (node (lf 7315267629) (lf 13825065024) (lf 7315267629) (lf 7315267629)) (node (lf 2023635) (lf 7674611224670521081870) (lf 2023635) (lf 2023635)) (lf 1135041812513980628)) (node (node (lf 7527046280383705464964) (lf 123154966773776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1126004372998013082) (lf 1008919572671742016) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2089183) (lf 8707745998485074772004) (lf 2089183) (lf 2089183)) (lf 3326217)) (node (node (lf 12013707411) (lf 10603446300) (lf 12013707411) (lf 12013707411)) (node (lf 15503777927) (lf 1044951123033391140) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 134155988795496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293511)) (node (node (lf 303139) (lf 1080980466318344220) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 104462731952136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735787) (lf 3441023))) (node (node (node (lf 13745036271621) (lf 139651063988278) (lf 13745036271621) (lf 13745036271621)) (node (lf 1062946280693907596) (lf 138552156323916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123159866671304) (lf 104463537258516) (lf 123159866671304) (lf 123159866671304)) (lf 8389615675)) (node (node (lf 113810124955783) (lf 13422002200) (lf 113810124955783) (lf 113810124955783)) (node (lf 1423205656265326620) (lf 950356287525617672) (lf 1423205656265326620) (lf 1423205656265326620)) (node (lf 106994141370981130044981282) (lf 9002803834970951778346) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522841)) (node (node (lf 3691192343) (lf 12482723868) (lf 3691192343) (lf 3691192343)) (node (lf 5167996939) (lf 1098994319367241776) (lf 5167996939) (lf 5167996939)) (lf 8255299691) (lf 3391835)) (node (node (lf 1876133) (lf 138549069316126) (lf 1876133) (lf 1876133)) (node (lf 132505178595529) (lf 792721504743063564) (lf 132505178595529) (lf 132505178595529)) (lf 62129856946225) (lf 131948911812632)))) (node (node (node (node (lf 1204359) (lf 10939727900) (lf 1204359) (lf 1204359)) (node (lf 1908913) (lf 123156845821996) (lf 1908913) (lf 1908913)) (node (lf 1990867) (lf 93467883945996) (lf 1990867) (lf 1990867)) (lf 1085498367919587536)) (node (node (lf 11476885643) (lf 139648916504640) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 109963645501494) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728667) (lf 1071953479075741744) (lf 1728667) (lf 1728667)) (lf 139105000128748)) (node (node (lf 88520417992845) (lf 983064) (lf 88520417992845) (lf 88520417992845)) (node (lf 581699) (lf 950349690858405902) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 114361021104176) (lf 7315693605) (lf 7315693605)) (lf 3326247)) (node (node (lf 12550627475) (lf 954865381221548060) (lf 12550627475) (lf 12550627475)) (node (lf 130305886871693) (lf 6493884492663606050824) (lf 130305886871693) (lf 130305886871693)) (lf 110016824881924623630434348) (lf 3260783))) (node (node (node (lf 2483200005) (lf 1335360) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 17046683702) (lf 26941055131685) (lf 26941055131685)) (node (lf 680007) (lf 130851279847436) (lf 680007) (lf 680007)) (lf 68727597867109)) (node (node (lf 81000834017453136398098442) (lf 927820693310242832) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1531963) (lf 123158724870208) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 6272640672762163413028) (lf 15101305037) (lf 15101305037)) (lf 9408965512754617893054)) (node (node (lf 114909770817673) (lf 8053587992) (lf 114909770817673) (lf 114909770817673)) (node (lf 7822338331541218279556) (lf 129756533358700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 129755526299716) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 105014031999119) (lf 123158724870172) (lf 105014031999119) (lf 105014031999119)) (node (lf 61028197523471) (lf 6493992579054663139336) (lf 61028197523471) (lf 61028197523471)) (lf 139104127590573) (lf 3506553))) (node (node (node (lf 2617368583) (lf 16912769148) (lf 2617368583) (lf 2617368583)) (node (lf 7315234829) (lf 983104) (lf 7315234829) (lf 7315234829)) (node (lf 1630359) (lf 8781442890692871716878) (lf 1630359) (lf 1630359)) (lf 8523800631)) (node (node (lf 1171471) (lf 79169132609552) (lf 1171471) (lf 1171471)) (node (lf 4362559517) (lf 1135023662652096576) (lf 4362559517) (lf 4362559517)) (node (lf 12986944728738600517712) (lf 114360215797796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293453)) (node (node (lf 15944596496403) (lf 109961766223900) (lf 15944596496403) (lf 15944596496403)) (node (lf 128107132035269) (lf 14161313828) (lf 128107132035269) (lf 128107132035269)) (lf 1621357445551800420) (lf 3457357)) (node (node (lf 1351843) (lf 123153356161052) (lf 1351843) (lf 1351843)) (node (lf 44535523155985) (lf 8781713103371979554824) (lf 44535523155985) (lf 44535523155985)) (lf 140203907735759) (lf 9664225296))) (node (node (node (lf 13490004103) (lf 1008913531397734458) (lf 13490004103) (lf 13490004103)) (node (lf 35737416605713) (lf 138552290541646) (lf 35737416605713) (lf 35737416605713)) (node (lf 761883) (lf 792723705108496420) (lf 761883) (lf 761883)) (lf 114248139091603013227069498)) (node (node (lf 927828394321764486) (lf 86865042718744) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 69823350956091) (lf 950340894631034892) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876163) (lf 107763548586026) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 10671546503) (lf 13825064988) (lf 10671546503) (lf 10671546503)) (node (lf 15772278987) (lf 950373883335802942) (lf 15772278987) (lf 15772278987)) (lf 16846266603) (lf 3408225)) (node (node (lf 1324087979878400006) (lf 900822190659158046) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 132505178595473) (lf 1098966279404814348) (lf 132505178595473) (lf 132505178595473)) (lf 62129722695761) (lf 139648916504600))))) (node (node (node (node (node (lf 548869) (lf 1597468) (lf 548869) (lf 548869)) (node (lf 1368229) (lf 954849988058808350) (lf 1368229) (lf 1368229)) (node (lf 123709085556881) (lf 7231862344203410636812) (lf 123709085556881) (lf 123709085556881)) (lf 13577312605488510795824)) (node (node (lf 900799099506311300) (lf 112163272884288) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124835161333661712) (lf 139652204838996) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 614427) (lf 1071946882005975076) (lf 614427) (lf 614427)) (lf 17114816755)) (node (node (lf 44531361898509) (lf 1144001175226662936) (lf 44531361898509) (lf 44531361898509)) (node (lf 69823216705591) (lf 950356287794053132) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892515) (lf 129753781469226) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 1261056275853246472) (lf 16912449564) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 44535388872717) (lf 14161674320) (lf 44535388872717) (lf 44535388872717)) (lf 16040943787) (lf 3162467))) (node (node (node (lf 1597579) (lf 13087522846) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 8264979109117012951084) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 102762089264516544363790356) (lf 9002803818478277361676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085497268139327664)) (node (node (lf 24740957888523) (lf 1144030866671910996) (lf 24740957888523) (lf 24740957888523)) (node (lf 16443138213) (lf 139646432968758) (lf 16443138213) (lf 16443138213)) (node (lf 1810525) (lf 12751994942) (lf 1810525) (lf 1810525)) (lf 2089087)) (node (node (lf 114908697059465) (lf 13422215192) (lf 114908697059465) (lf 114908697059465)) (node (lf 11953940561512599404548) (lf 14161133582) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443580645) (lf 129754184122416) (lf 16443580645) (lf 16443580645)) (lf 3162419)) (node (node (lf 1302559) (lf 112155286831132) (lf 1302559) (lf 1302559)) (node (lf 130306960629957) (lf 6124958618387998687240) (lf 130306960629957) (lf 130306960629957)) (lf 132507057873069) (lf 3457393))) (node (node (node (lf 11074084997) (lf 1638595) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 123157785346106) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038938879508502) (lf 936836692953399310) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664576213)) (node (node (lf 112711552835723) (lf 94567664025616) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015911211163) (lf 954875276826345536) (lf 105015911211163) (lf 105015911211163)) (node (lf 1135030266232471756) (lf 93469494558756) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3293443)) (node (node (lf 7674638247921714299016) (lf 1080976068271767576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 6912860231) (lf 950350791846445092) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 8781713142954398154832) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 927853678659469340) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912858300559) (lf 6494019600652427411464) (lf 114912858300559) (lf 114912858300559)) (lf 8855504637150434525356) (lf 3375485))) (node (node (node (lf 11208351879) (lf 107214866432054) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 15034024032) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973385241) (lf 114358739402766) (lf 5973385241) (lf 5973385241)) (lf 13872496543863466164312)) (node (node (lf 9961593089371192508422) (lf 1080943082922835984) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4362444829) (lf 139646433427520) (lf 4362444829) (lf 4362444829)) (node (lf 123709622460577) (lf 7674638259462424887334) (lf 123709622460577) (lf 123709622460577)) (lf 3522833)) (node (node (lf 14295408787) (lf 1144001175226662940) (lf 14295408787) (lf 14295408787)) (node (lf 8560226109437932765320) (lf 1062965521945559082) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175145189) (lf 3391829)) (node (node (lf 1315075282931302404) (lf 10603642910) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 53331750395921) (lf 6493893502061884063756) (lf 53331750395921) (lf 53331750395921)) (lf 1080995317913796814) (lf 286744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13423108124) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450149) (lf 8265096195010743402526) (lf 1450149) (lf 1450149)) (node (lf 132505178546321) (lf 8781388846397831544844) (lf 132505178546321) (lf 132505178546321)) (lf 132507192107217)) (node (node (lf 9597722763) (lf 123156241842240) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 139653010145376) (lf 16174686353) (lf 16174686353)) (node (lf 1810635) (lf 792727003643379754) (lf 1810635) (lf 1810635)) (lf 16846250171)) (node (node (lf 26939175837705) (lf 524312) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819316894) (lf 950373879980359692) (lf 12819316894) (lf 12819316894)) (node (lf 1990851) (lf 8781505959779352690736) (lf 1990851) (lf 1990851)) (lf 3260709)) (node (node (lf 1946378251) (lf 112155286749212) (lf 1946378251) (lf 1946378251)) (node (lf 100344237589254090412032012) (lf 15570985064) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613) (lf 3178857))) (node (node (node (lf 872488965) (lf 548918) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 13690830902) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117540287063797563540) (lf 107761535320076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662515)) (node (node (lf 24740957921293) (lf 1008885487810838544) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443023509) (lf 102262634971194) (lf 16443023509) (lf 16443023509)) (node (lf 6510321693) (lf 13959954512) (lf 6510321693) (lf 6510321693)) (lf 14093884494345342271550)) (node (node (lf 88520417976457) (lf 102258876825624) (lf 88520417976457) (lf 88520417976457)) (node (lf 125907840344261) (lf 116009483894820) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 114361155321906) (lf 15906676901) (lf 15906676901)) (lf 3309875)) (node (node (lf 10551960982613777367054) (lf 131948912050204) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8707854109071898132676) (lf 78074452492296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104396091621) (lf 3195253))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (node (lf 3288703013) (lf 139650460008506) (lf 3288703013) (lf 3288703013)) (node (lf 2023641) (lf 7674584203072756809742) (lf 2023641) (lf 2023641)) (lf 16980549861)) (node (node (lf 112711552835717) (lf 13422952464) (lf 112711552835717) (lf 112711552835717)) (node (lf 855786745484361882) (lf 1135019264605519936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778271) (lf 8781442902787499622436) (lf 778271) (lf 778271)) (lf 3178761)) (node (node (lf 3422724115) (lf 123153356161048) (lf 3422724115) (lf 3422724115)) (node (lf 13490512007) (lf 950363985986175012) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 8781713156148537688168) (lf 16040911015) (lf 16040911015)) (lf 3260741)) (node (node (lf 15033704606) (lf 1008919572671741980) (lf 15033704606) (lf 15033704606)) (node (lf 8191291231262545068174) (lf 8560081958509419560968) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1957999) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 131954482479158) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 116561923440716) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101272277) (lf 93468420816916) (lf 15101272277) (lf 15101272277)) (lf 1693419988130267224)) (node (node (lf 113809185431687) (lf 86863432089624) (lf 113809185431687) (lf 113809185431687)) (node (lf 1423172670513840156) (lf 1008922872817385556) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 1013431976714698912) (lf 7010555475006696325162) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424537)) (node (node (lf 1677910035) (lf 954857684640038940) (lf 1677910035) (lf 1677910035)) (node (lf 1663051) (lf 1062965522348212272) (lf 1663051) (lf 1663051)) (lf 1925227) (lf 3424599)) (node (node (lf 10773348923200854310916) (lf 123155906297886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 132505178595533) (lf 81373255860236) (lf 132505178595533) (lf 132505178595533)) (lf 1974385) (lf 107214866432024)))) (node (node (node (node (lf 1335429) (lf 116561319460892) (lf 1335429) (lf 1335429)) (node (lf 1908901) (lf 13423181868) (lf 1908901) (lf 1908901)) (node (lf 696403) (lf 7674611223571009454092) (lf 696403) (lf 696403)) (lf 132507057856721)) (node (node (lf 10403045515) (lf 10939727936) (lf 10403045515) (lf 10403045515)) (node (lf 11289920815357025861650) (lf 17046683768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1826971) (lf 882802294725836848) (lf 1826971) (lf 1826971)) (lf 14020088513050675347548)) (node (node (lf 10035389090457605750796) (lf 14227767320) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362592305) (lf 1098994316951322636) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 8707800048277673082928) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 10671579283) (lf 102258876825628) (lf 10671579283) (lf 10671579283)) (node (lf 100344827939109294114897932) (lf 720652915320127496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68726792233005) (lf 3178861))) (node (node (node (lf 1409392645) (lf 12482797626) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 16107044918) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 729159) (lf 127552744914956) (lf 729159) (lf 729159)) (lf 2007157)) (node (node (lf 80999653353768227677749252) (lf 79169132396560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578646) (lf 9372026955618059157562) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241755165) (lf 15839002732) (lf 6241755165) (lf 6241755165)) (lf 1148555360443547838)) (node (node (lf 114909770817677) (lf 13422297112) (lf 114909770817677) (lf 114909770817677)) (node (lf 125908377247941) (lf 122607358967856) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 130854635290686) (lf 1892455) (lf 1892455)) (lf 3244349)) (node (node (lf 105014166282391) (lf 112163608428572) (lf 105014166282391) (lf 105014166282391)) (node (lf 8707854107422429315212) (lf 1071944681372106760) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091565) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 16107724912) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 14227767360) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728663) (lf 7231916388498450808846) (lf 1728663) (lf 1728663)) (lf 2023543)) (node (node (lf 918828891648401546) (lf 131951059927056) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1126002723126591642) (lf 1144027563506122816) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826975) (lf 8781532974780047196196) (lf 1826975) (lf 1826975)) (lf 3195149)) (node (node (lf 12013723795) (lf 86865042718748) (lf 12013723795) (lf 12013723795)) (node (lf 8486430125394151096454) (lf 1062965521542905892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 130857722298476) (lf 1908841) (lf 1908841)) (lf 3375437)) (node (node (lf 319523) (lf 1135023662652096540) (lf 319523) (lf 319523)) (node (lf 1712209) (lf 8781587002582412951560) (lf 1712209) (lf 1712209)) (lf 132507192090831) (lf 3506559))) (node (node (node (lf 1188959098322862084) (lf 107214866481210) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062944631225090188) (lf 139651667968076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 761939) (lf 114359142055956) (lf 761939) (lf 761939)) (lf 8523833459)) (node (node (lf 711647915559436422) (lf 112155286536216) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564735) (lf 1062965519663857672) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 96768432144426) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 2080563219) (lf 524316) (lf 2080563219) (lf 2080563219)) (node (lf 13893214411) (lf 14161412144) (lf 13893214411) (lf 13893214411)) (lf 7449960523) (lf 3440987)) (node (node (lf 11611185285) (lf 139648580960286) (lf 11611185285) (lf 11611185285)) (node (lf 114912858284177) (lf 936836692819181580) (lf 114912858284177) (lf 114912858284177)) (lf 62129856913489) (lf 131948912074776)))) (node (node (node (node (lf 1335431) (lf 138551552344092) (lf 1335431) (lf 1335431)) (node (lf 15637815433) (lf 131952938975276) (lf 15637815433) (lf 15637815433)) (node (lf 1728659) (lf 7231916387398939181068) (lf 1728659) (lf 1728659)) (lf 1085498367919587504)) (node (node (lf 13624500363) (lf 112163609403468) (lf 13624500363) (lf 13624500363)) (node (lf 1466533) (lf 13422297142) (lf 1466533) (lf 1466533)) (node (lf 2056395) (lf 11812470832) (lf 2056395) (lf 2056395)) (lf 139105000128732)) (node (node (lf 97316511015053) (lf 16912449560) (lf 97316511015053) (lf 97316511015053)) (node (lf 1614019) (lf 950350790370050062) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 8707908134668730171440) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 12550627467) (lf 1008908577555300380) (lf 12550627467) (lf 12550627467)) (node (lf 130306155323589) (lf 7231754255613330292744) (lf 130306155323589) (lf 130306155323589)) (lf 110016824868412175078228012) (lf 3285391))) (node (node (node (lf 4630683653) (lf 548928) (lf 4630683653) (lf 4630683653)) (node (lf 3288703019) (lf 12482773050) (lf 3288703019) (lf 3288703019)) (node (lf 778311) (lf 134149814779916) (lf 778311) (lf 778311)) (lf 68727597867093)) (node (node (lf 81000834017453136196747268) (lf 954842291477118992) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228341811) (lf 131954818023488) (lf 4228341811) (lf 4228341811)) (node (lf 16980386013) (lf 6494019616045590200356) (lf 16980386013) (lf 16980386013)) (lf 3162371)) (node (node (lf 114910844559497) (lf 138546787123224) (lf 114910844559497) (lf 114910844559497)) (node (lf 8412634141899923931268) (lf 129757338665068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 130855037943876) (lf 7449927751) (lf 7449927751)) (lf 3408193)) (node (node (lf 8191075032088930599054) (lf 131954818023452) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100949364644900102929465414) (lf 7231862342004387381256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 130307497500845) (lf 3539321))) (node (node (node (lf 2617434119) (lf 16912449603) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292621) (lf 16912449600) (lf 97318390292621) (lf 97318390292621)) (node (lf 2023575) (lf 9002803819577788989454) (lf 2023575) (lf 2023575)) (lf 17114783987)) (node (node (lf 17043571204107) (lf 1143993478645465104) (lf 17043571204107) (lf 17043571204107)) (node (lf 8389140539) (lf 1080987063388209216) (lf 8389140539) (lf 8389140539)) (node (lf 1585320401457348696) (lf 127554355527716) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162383)) (node (node (lf 15944596496389) (lf 918821190502694940) (lf 15944596496389) (lf 15944596496389)) (node (lf 114912455598217) (lf 14966620196) (lf 114912455598217) (lf 114912455598217)) (lf 132506789404873) (lf 3359055)) (node (node (lf 1368227) (lf 1135030259721961500) (lf 1368227) (lf 1368227)) (node (lf 62128917192783) (lf 130851011411976) (lf 62128917192783) (lf 62128917192783)) (lf 140203773485263) (lf 13087408144))) (node (node (node (lf 9731907717) (lf 1080971125435793466) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446957) (lf 123159530176596) (lf 62126769446957) (lf 62126769446957)) (node (lf 1007711) (lf 855774099891798052) (lf 1007711) (lf 1007711)) (lf 17114833147)) (node (node (lf 927828394254614662) (lf 86865713807384) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35738356211743) (lf 116009215295500) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876131) (lf 8707800044979138199594) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 1261021641035644936) (lf 14227767324) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 13893197963) (lf 1044951124778221630) (lf 13893197963) (lf 13893197963)) (lf 15906726091) (lf 3440993)) (node (node (lf 1324114368157466630) (lf 8855274911780210950174) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 123709085556937) (lf 10738565132) (lf 123709085556937) (lf 123709085556937)) (lf 62129722695729) (lf 139651063988248))))) (node (node (node (node (node (lf 90119) (lf 13086670876) (lf 90119) (lf 90119)) (node (lf 1450151) (lf 1008893184392560670) (lf 1450151) (lf 1450151)) (node (lf 132505178579089) (lf 7674584201973245181964) (lf 132505178579089) (lf 132505178579089)) (lf 13577312605488242360368)) (node (node (lf 1138699) (lf 113260637044800) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 131956428636256) (lf 11879686289) (lf 11879686289)) (node (lf 1007643) (lf 11007164452) (lf 1007643) (lf 1007643)) (lf 17114816747)) (node (node (lf 26939175854089) (lf 11543085080) (lf 26939175854089) (lf 26939175854089)) (node (lf 69823216705567) (lf 1004399483322499084) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990891) (lf 130853293113386) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 1269787) (lf 17046683676) (lf 1269787) (lf 1269787)) (node (lf 59928820162573) (lf 1062977069569114216) (lf 59928820162573) (lf 59928820162573)) (lf 16846250155) (lf 3195235))) (node (node (node (lf 1597587) (lf 109962102816798) (lf 1597587) (lf 1597587)) (node (lf 10994736881380184383522) (lf 12482723894) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 102762974726248130400632852) (lf 96766418878476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679219)) (node (node (lf 42333143932939) (lf 711647907975200784) (lf 42333143932939) (lf 42333143932939)) (node (lf 1351829) (lf 927843783054721082) (lf 1351829) (lf 1351829)) (node (lf 6510321749) (lf 13154648132) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902529118)) (node (node (lf 97317584773263) (lf 123151745204248) (lf 97317584773263) (lf 97317584773263)) (node (lf 11953940565910645915652) (lf 950349691261059092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 130853695766576) (lf 15638241477) (lf 15638241477)) (lf 3195187)) (node (node (lf 10551960965571011592206) (lf 113254932676636) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 121509793800333) (lf 6272532570977943535624) (lf 121509793800333) (lf 121509793800333)) (lf 139104127639757) (lf 3482023))) (node (node (node (lf 13221568645) (lf 13691805772) (lf 13221568645) (lf 13221568645)) (node (lf 3020251149) (lf 131953878499386) (lf 3020251149) (lf 3020251149)) (node (lf 1777875) (lf 10738581518) (lf 1777875) (lf 1777875)) (lf 16980549875)) (node (node (lf 95117487743109) (lf 9664118800) (lf 95117487743109) (lf 95117487743109)) (node (lf 138001528610987) (lf 1008918473160097856) (lf 138001528610987) (lf 138001528610987)) (node (lf 794719) (lf 7010555471708161441828) (lf 794719) (lf 794719)) (lf 3326211)) (node (node (lf 7674638256168252850316) (lf 1008922871206674456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12027736546106338197510) (lf 950352990869733412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 129756331606096) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 123705863954577) (lf 954875276826345500) (lf 123705863954577) (lf 123705863954577)) (node (lf 131405666967695) (lf 93467615510536) (lf 131405666967695) (lf 131405666967695)) (lf 9298240007368015970476) (lf 3391869))) (node (node (node (lf 13355835527) (lf 13086752822) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 16913072252) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120967257) (lf 130851414065166) (lf 8120967257) (lf 8120967257)) (lf 1693419988264583272)) (node (node (lf 87420906365067) (lf 79172890787856) (lf 87420906365067) (lf 87420906365067)) (node (lf 8389140525) (lf 1144052852273938496) (lf 8389140525) (lf 8389140525)) (node (lf 1013431976714764496) (lf 114360350015526) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3277077)) (node (node (lf 14295408773) (lf 11543085084) (lf 14295408773) (lf 14295408773)) (node (lf 8560262138234951729288) (lf 14161362986) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638241481) (lf 3424597)) (node (node (lf 1315106069726666786) (lf 102265185058846) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 62127843418129) (lf 7674485122781442850828) (lf 62127843418129) (lf 62127843418129)) (lf 1144046262788374734) (lf 548888)))) (node (node (node (node (lf 1106053) (lf 13423370268) (lf 1106053) (lf 1106053)) (node (lf 11879620745) (lf 11543167020) (lf 11879620745) (lf 11879620745)) (node (lf 132506252353681) (lf 90169349013516) (lf 132506252353681) (lf 132506252353681)) (lf 132507192107185)) (node (node (lf 10403029131) (lf 123158389325888) (lf 10403029131) (lf 10403029131)) (node (lf 131953275011216) (lf 138554572243056) (lf 131953275011216) (lf 131953275011216)) (node (lf 2056413) (lf 1062942981286101034) (lf 2056413) (lf 2056413)) (lf 2072701)) (node (node (lf 44531361882121) (lf 1638424) (lf 44531361882121) (lf 44531361882121)) (node (lf 17047216314) (lf 1004417075508805644) (lf 17047216314) (lf 17047216314)) (node (lf 8929278100447367282850) (lf 7674728336952530599984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 3959660571) (lf 116553870131228) (lf 3959660571) (lf 3959660571)) (node (lf 100344827885064449117683724) (lf 15839420524) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129722712141) (lf 3211625))) (node (node (node (lf 1409359877) (lf 1597494) (lf 1409359877) (lf 1409359877)) (node (lf 837764100167843978) (lf 13825065014) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9003002018649834406036) (lf 8707800028486463782924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846348531)) (node (node (lf 42333143965709) (lf 1080943082922508304) (lf 42333143965709) (lf 42333143965709)) (node (lf 134152365310100) (lf 1135009369000771642) (lf 134152365310100) (lf 134152365310100)) (node (lf 8389369941) (lf 1071984265401319528) (lf 8389369941) (lf 8389369941)) (lf 115457101795695841518534718)) (node (node (lf 97316510998665) (lf 109963645501464) (lf 97316510998665) (lf 97316510998665)) (node (lf 112713432342661) (lf 122606553661476) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 114361960628286) (lf 16443547845) (lf 16443547845)) (lf 3359031)) (node (node (lf 88521357615247) (lf 8053587996) (lf 88521357615247) (lf 88521357615247)) (node (lf 8117504253868195217548) (lf 6493920521460625080328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057823949) (lf 3252619))) (node (node (node (lf 11074183301) (lf 15033983072) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1638464) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777815) (lf 8781388847497343172622) (lf 1777815) (lf 1777815)) (lf 16980549845)) (node (node (lf 774698310208405636) (lf 112159850332176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1126004372998078634) (lf 1144026463994478656) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843423) (lf 96768029491236) (lf 1843423) (lf 1843423)) (lf 3211529)) (node (node (lf 3422773267) (lf 1144037459110920216) (lf 3422773267) (lf 3422773267)) (node (lf 15503843527) (lf 950373881590972452) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 129757942218856) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 123156108132496) (lf 1144027563506122780) (lf 123156108132496) (lf 123156108132496)) (node (lf 8781650092566125297806) (lf 8781442887394336833544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826572574799) (lf 3383707))) (node (node (node (lf 1122313) (lf 138551552344118) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 123158993305676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564368585) (lf 7674638249566820237332) (lf 14564368585) (lf 14564368585)) (lf 2056315)) (node (node (lf 113810124972175) (lf 229400) (lf 113810124972175) (lf 113810124972175)) (node (lf 1423205656265441324) (lf 9371954912317672259668) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 1013431976446263456) (lf 7674638261661448142890) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473689)) (node (node (lf 2080579607) (lf 1008900880973791260) (lf 2080579607) (lf 2080579607)) (node (lf 5302231115) (lf 1062972119417978928) (lf 5302231115) (lf 5302231115)) (lf 7449976939) (lf 3490135)) (node (node (lf 1417381) (lf 131951999451166) (lf 1417381) (lf 1417381)) (node (lf 114912858316945) (lf 738678309214519308) (lf 114912858316945) (lf 114912858316945)) (lf 62129856946281) (lf 13086752792)))) (node (node (node (node (lf 1597573) (lf 123156241842204) (lf 1597573) (lf 1597573)) (node (lf 15637717129) (lf 112161729380396) (lf 15637717129) (lf 15637717129)) (node (lf 1745107) (lf 8707628891700623392780) (lf 1745107) (lf 1745107)) (lf 132507057856689)) (node (node (lf 11476787339) (lf 13087211584) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 139654889193596) (lf 12550824083) (lf 12550824083)) (node (lf 1728715) (lf 936845490254381104) (lf 1728715) (lf 1728715)) (lf 139105067245805)) (node (node (lf 10035389090457605734408) (lf 15033171992) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 175926223028272) (lf 14161117196) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258149) (lf 8781587024572645507120) (lf 7047258149) (lf 7047258149)) (lf 3227943)) (node (node (lf 10671579275) (lf 109963645501468) (lf 10671579275) (lf 10671579275)) (node (lf 130305886871749) (lf 6051162634893771505672) (lf 130305886871749) (lf 130305886871749)) (lf 110016824881924623630630956) (lf 3244397))) (node (node (node (lf 2483134469) (lf 13087752250) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578863022218) (lf 983094) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 974937) (lf 8781713105571002810380) (lf 974937) (lf 974937)) (lf 68727597867123)) (node (node (lf 81000833945388945089052676) (lf 109960826683408) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512780695877238806) (lf 113263120072768) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8389369885) (lf 15973220462) (lf 8389369885) (lf 8389369885)) (lf 1148555359906676926)) (node (node (lf 114910844559501) (lf 112155286831128) (lf 114910844559501) (lf 114910844559501)) (node (lf 117111747289221) (lf 116011631378500) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 127556503011396) (lf 7449944167) (lf 7449944167)) (lf 3277117)) (node (node (lf 105014166282383) (lf 113263120072732) (lf 105014166282383) (lf 105014166282383)) (node (lf 8707854109071898083468) (lf 10738532360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057627309) (lf 3449251))) (node (node (node (lf 1006706695) (lf 1597560) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 15033172032) (lf 3020201997) (lf 3020201997)) (node (lf 1827015) (lf 7674638246268285353998) (lf 1827015) (lf 1827015)) (lf 8523817079)) (node (node (lf 918828891447050372) (lf 138548129792016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227823600260169882) (lf 1008922871206674496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 8707800041680603316260) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 837756396002066460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 114912455614661) (lf 1062972118612672548) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642343) (lf 134156257230956) (lf 66528037642343) (lf 66528037642343)) (lf 3391821)) (node (node (lf 352291) (lf 1144030862041055260) (lf 352291) (lf 352291)) (node (lf 53331750412365) (lf 114358336749576) (lf 53331750412365) (lf 53331750412365)) (lf 140203907735783) (lf 9663963152))) (node (node (node (lf 1188963496369373188) (lf 109964250529850) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062946280693858444) (lf 116562057658446) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 761931) (lf 130851816718356) (lf 761931) (lf 761931)) (lf 8523833451)) (node (node (lf 927820697673220230) (lf 116553869918232) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35738356244535) (lf 1098994316682887176) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 97867943788586) (lf 1925349) (lf 1925349)) (lf 3440925)) (node (node (lf 3691241495) (lf 1638428) (lf 3691241495) (lf 3691241495)) (node (lf 15772262603) (lf 14161428530) (lf 15772262603) (lf 15772262603)) (lf 7449960491) (lf 3318163)) (node (node (lf 15369347237) (lf 86865714003998) (lf 15369347237) (lf 15369347237)) (node (lf 132506252353743) (lf 1044923083876270092) (lf 132506252353743) (lf 132506252353743)) (lf 62129856913457) (lf 138546787147800)))) (node (node (node (node (lf 1597575) (lf 139651063988252) (lf 1597575) (lf 1597575)) (node (lf 1908873) (lf 11543707692) (lf 1908873) (lf 1908873)) (node (lf 1744981) (lf 7674638245168773726220) (lf 1744981) (lf 1744981)) (lf 8892402629997261095088)) (node (node (lf 7453250302387237781643) (lf 113263121031246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466517) (lf 112155286831158) (lf 1466517) (lf 1466517)) (node (lf 1663131) (lf 11946688562) (lf 1663131) (lf 1663131)) (lf 139105000063196)) (node (node (lf 114908697059469) (lf 17046683672) (lf 114908697059469) (lf 114908697059469)) (node (lf 1630403) (lf 950356287928270862) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 8781695110963702595632) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 1946378261) (lf 1080966172666970140) (lf 1946378261) (lf 1946378261)) (node (lf 114912724033677) (lf 76974940848136) (lf 114912724033677) (lf 114912724033677)) (lf 110016824881924623227781164) (lf 3375473))) (node (node (node (lf 4630814725) (lf 1597504) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 13423296570) (lf 26941055131661) (lf 26941055131661)) (node (lf 974919) (lf 6493920524759159963662) (lf 974919) (lf 974919)) (lf 66528306045013)) (node (node (lf 81000834017453136398098436) (lf 1008885487810871312) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4228341803) (lf 138551887888448) (lf 4228341803) (lf 4228341803)) (node (lf 14832804045) (lf 7010528450110397169700) (lf 14832804045) (lf 14832804045)) (lf 3252619)) (node (node (lf 114910844690577) (lf 139646432968728) (lf 114910844690577) (lf 114910844690577)) (node (lf 8412670170696942895236) (lf 1310803) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 8707908152260916215888) (lf 7449927719) (lf 7449927719)) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 13422755868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100948774286038799349235726) (lf 8781388844198808289288) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104127393965) (lf 3187075))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577771) (lf 17046683712) (lf 130304007577771) (lf 130304007577771)) (node (lf 9076798002143725928598) (lf 96766553096206) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114783975)) (node (node (lf 17043571204103) (lf 918813493921579024) (lf 17043571204103) (lf 17043571204103)) (node (lf 3959791645) (lf 1135030259721961536) (lf 3959791645) (lf 3959791645)) (node (lf 1585320401457348688) (lf 8781713118765142343716) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375377)) (node (node (lf 46731190542357) (lf 927828389891653660) (lf 46731190542357) (lf 46731190542357)) (node (lf 128106595131529) (lf 1062965521677123622) (lf 128106595131529) (lf 128106595131529)) (lf 16175145191) (lf 3457359)) (node (node (lf 1400995) (lf 131949449314332) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 720654015100207116) (lf 53331750412305) (lf 53331750412305)) (lf 140203773452495) (lf 107212047826960))) (node (node (node (lf 110510650499205) (lf 1135014320964337722) (lf 110510650499205) (lf 110510650499205)) (node (lf 62126769446929) (lf 131955623329876) (lf 62126769446929) (lf 62126769446929)) (node (lf 1007699) (lf 936838893184614436) (lf 1007699) (lf 1007699)) (lf 16980599027)) (node (node (lf 1187857) (lf 109961766223896) (lf 1187857) (lf 1187857)) (node (lf 69823350956087) (lf 122606285062156) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925351) (lf 8781587021274110623786) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 10330573011789929414664) (lf 15033171996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8634004080183119200394) (lf 14161526846) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906726059) (lf 3490145)) (node (node (lf 15503515783) (lf 9371783745845017919518) (lf 15503515783) (lf 15503515783)) (node (lf 132505178579145) (lf 6125057699778824273932) (lf 132505178579145) (lf 132505178579145)) (lf 62129722499121) (lf 286748))))))
set_option maxRecDepth 524288 in
private def p22186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13541a483f51c5d3a5e32c866a9c8f13542ed80ef0d6611647234e95819200a2212c41508493a4e20781c89d2312c4747c15f1c0d38062668e009d1b110c33546df8e561b7a739c4b51ce53a2e30487b50f6e1e8a37dc6fb0f9e1ec433546c5801a1ddc3624e89895a0624721c4cd1c8536ce0ef8db29d0f05bc0c04d61899a0c246b0475d81aa02bc61346e58e8e1b92395c7cf0eb910e602080ce830b077c395417d830a10e40be442b882e10aa742c0af07b604526fec4171bf91e963d387a49d0705cc7204e6b898e39aa3cac4170982193c3ca4e81862a329273fc73b062d39562328e549cfb130c34f4e7b87e635fa735ce5d1ca51f1e73587c69cdb0c1c6b9c4cb1ae5361e2358e6c8ddb12d405786ed1b0e068a73cc46b096e10540af863d084e399673286689ccf10540af8e669cef059c0b280289ceb13043504e73815e068a738c6350d3539be1ba84a29c9f131c25586711c9d39b60c08df50cd139ae3e487b29cd312c40af816f1c0d35ce6b981a89caf134c72b4e678c7a109a700c1a91c020c5a732cd8d0f651cbe3e7872e9cc71ecc3344e619c321ec23b5c7cf0ed6111272fc65d0cbe143a72ece1d062d38462438e109cb7133c204847109cd1d163a387448ebf1e9c3af4e5982be18f47034e578cfa1ad26f2c64f1bc939560af81809ca7119c25684dc9ca3131c32c8679060a393e3548e1b09b9393620784ec9c9713541858d689c93106c2514e4787f60f42722c4bb0806139a707c4ad1c1d37a620b8de89c87383c0b7878303521c163a387048e631edc3984e41895a11a47078e3f830238f63be8e3b8f6e1bb271cc4bd1c6f1a0c34e477f8e761d0c3e787810df61dfc0d4847b09b937fe6ff87cc9c3f387c37d4e3588d2131c0c98e23035138ce1e385e48d0b1a1c342850e8c67106c34286329c63134c344830b0d7538be07783cc885f105c25f842e9c5b105c217442b865610aa715c417085538a63c0877e9c4f15e43058df09c4b1bd43754e239aea0602710c4bd0d39175e2e985d70a1d387e3e787789c0f119420a8e069c3b1dfc3c087429c371de470cc7cf0f99385e08081a29c2b130c2d9869e9c27132c32d82ff0d513846265865b06121aa2707c46909b938361a483689c171f243e34e09899a0be40c981a88ecf1edc3b34e07884e06043b2c7650f921baa381c7810e051bd63e486f49c0b12f42754e038efe1e043dd4e018df637fe3e7873a8b97133c2e541e9807e07a26fec4bf065610b26fdc46b030537e60488db28e2701d438987bf0d9915462a8854f08bd37de2c285e29beb1eec378c7810de137ce04880ce9be3148c2e24dc58afe0244132823481b3026c25140d581aa004406c470b9b8a1c2a1dbc54d0b0a0edc1004def8afe08c26f6c57904e91396225844d09c91cde3ce87369bd7150c2f14de9897210ba6f3c09704653796260869c9bc7128c6ae839901ad378638e87069bbf003c07a474f8eee1d3a6eec7170e0d376e1cd83ab094515c62b8859c8b2f17bc2cb4dd9869a00a26ebc08b0179375618c8421064d374e0f084ff0a0e080400d829a9ab715dc6ad4dd183c2006401082010a020a6a6e7c1d30a3e079a6e6c089020602d26e5c5ed0b8137262bc85c29b8f06740cd80288dab1f0436a46bd8d7a0032140c103050137163d787348f5b1eb43e0878e86830c741d483409b870c6428e842106511e56237842e8e4b0e941cb84a28de71efc39246cb8d961bca351c49d0765165e2b785370b2e13cc3ca87bf0f091a6e34d848f0d45370618e83408f3313cc38a87c10f0d1b2636487988e2f1efc38946bf8d7e1c5a3c5c4f30d921e2a6dfc5c10af615f4251471f8e2a1f0438f472b8afe08ca149c14d05251b0e361872a9b7b0c740298533067936ee18e80530a660cfa38ec7bf0e3936e638a87278f821c9a1dbc01904650ec61db848d076136de1bc83b28db71ddc36d47978f2e36d63d7870a83db146c01d81ec8f131afc3c484f29b67161411945cb897211b427445c78b8e13dc2e54db183ae016c0fe4daf8f9e1bea07dc4450dfe1edc3b640f981f2006407d4dad80b214ec0fe4dab813a128a6d4c62d0a4a194a6d3c50f0bb217126d2c0970afe08da6d1c54d0af217aa6d0c6570cd6367e18b87b50f6e1cfa272c4cf09ca1acc24e83ca9b3b133c238840b09d1366e13f89189b33133c20b846d08bd365e26783eb06ea0f326bfc4d11afd32ee0ea81d303ae32ea6cac09104ba033a6c9c5850bc936462c382329b1f160c2f0468b8d1a1a2c287436b832e00a21b2c36b08960d922c1c5830b02128a6c6c7c90ec9362e25884251b13068c3b38d878f6e1bda6c2c4ad0346136c37a87c90ef5360e1be83d297df2fbc1068bf29b0328fc1858a689aff0d241e84d7d8d121ada6bdc4cf07fa12ec2734d798d061a826bbc375075917a62c282368bcf17a427f85e69aeb1bec3e786e89ae71aa4167c7030f021f52166c2cf09420b326b8c179032a0712512c5a70b72143a4b7ca25133a0b644b74a2585b60b945124d6f84fe0f9c05781149adb13340c48d649ad716a42dd850e9ad306640df4d6788d619a26b2c2fd1ac1358e2638461094e13726b0c1770351357e26383e908d2138226cc46909b1357604780930945356e0eb82bf044d30160e981e8973b301401b803117393016602802d1779) (q (ReplayFast.packedGroup 6 0x385e35a86b70cba16842eb8e158c9a1a6a3e6cea1097a100c2d98eff1c291da63e687788ec7130c2d983ac8df30f94057877682ff05bc0c4846502be12c40bf84270ec61da46d786f91c2e069a6f7c6351bdd3d7e7888d751ac1028e05780a3064a1d440064f5d8096033a7adc09700513d6603d80289eaf148c34d40718f1601c40064e6382be398a7aac4f30e913d4e0b78f5182be1e127a7c48d09cd3d3604882329e97011c6e04f498642128a7a3c4a709b53d162ed83ca9c6f18d471b42cf859e1ab27a1c45d03893d062a185250a1d3cfe2c4809d04653cf639987310e0638463e98e109e77195c33445678ac2159c2874f398a523cde2bc850e9e6b1a241684f3383f20ada638c7510e21177e688842118e117762ef85dd0a1d0cf6295833c9ac306246b04f31831206a23cec591077e1e741c846c78d8e1eea797ce850be60e423c4c7890e693cb63dd8e2909b93cae04680ce9e531dc43344f2786920f2a784c5911e120e2a2d0c5ad0b413c961b7876c8677013419d4f23893e0eca790c04d0a5e0cfa76cced9084d3c7e19f852b07653c760328200876b0ed43504d7787da35da2c7c58f07213c6e2998dc09e330c0c0c98ec89e2f15e42e24f158dd63c4e0578efc9e2305cc72a4f0f9cca109a786c04d067905fe0bf84269e170e44784c4830d290ed624e83b49e0f0c2c782c6890d691d7e3af87009e073a9c2514f01808e01041d84eff893a0ecc1d6804d067d3bf625a86f50eae068c242838c9df701240674ef989061a9a77bc4870d513bd66d78e191c2338446b047b588da1ed2779c37b0baa0f2a778c6710cae1a9a6facee11bea3a5a777c19903893bb628086529dd7025c6d94ee99dc237d46b34ee78cae1aa2754c6351d513b962c183c906fd3b8e1a483cc9dc305cc0c14e4f8cae393a3b7c76f0f1d3b7e04680d69b1312dc0af8d891ccd3b760b78189034d3b6e25684dd03121de46d781a69db336343bd84dc9daf07e41104ed5884a36343bd84da9da705e40144ed18cae19c43544ecf837a06641874ecd8b221812765c46905293ae605080db02853a661ba83ca9cc7119431e84af084e381c6c684431cc53a3624283be9ca7145c6024e5182f2055a723c54d040139062c185e49bdf163434d4da78cfa1ada6c5ce3b0ee211ac7468e5482ff1d940bf4d859b5e1de414a47cf8cfa1aca3e4ceb90d651f0e1b783bc8f8338ac716816706791efe021804708591ede31a815908611ed625c84e68f4f0e2c1de879d8e561d523c9c5791b4d1e1e7238e988f0b131c720477f898e1dfa3c0c4151b151dde2638d848eeb119c72841e98a4207a23b9c4c71ca513860ef8dee876f077c1db429383b20a4a0f6c1d303d906ae26681aa83f707540fd4295898e1382114c1d9052907f60ea81fc83af075c114422583ae0892113c1d7044d0c9618c8324864f0c64193432986320ca20f3c1d303cd0efe26483be884f10542134423882a108a26fc4c709bd1aa626586a8834f13340d341ad899a06b2355c4cb0d551a9e26586a68d5f132c35743c389920f0a1dec4c907790f0626483c083d7074c0f541e583a60792363c7810d8d1b8e3c086e28edf1f043b7474b8f821d2a384c7c10e111d6e3d3875a8dc31e9c37044458f6e11123b8c7b70f691d4e3e487528eaf1f243ab476d8f9e1db239cc7390f251d4639c8750868f1ddc1a346d18eee1b4233dc79d0cf51b9e3ce86e689e71efc27946bd8f7e1af236ec7bf0db919ee3e1867a89e71e14279476f8f0e13ca244c77509111db63b884888ea71dcc24444458eda1112363c76f08890d1e3a98346801b1b1c00646c18d820032736c6570cf2064c7364ec982ee06a626681a889b7131c26d442b88de12fc21546ad89961ab26b3c6591acd35962668d649c0b134c7024dc3807a370a6f3c1df1bcd37e60ef8df89b4b077c6d24ec78a9a364a6c8c1df1b2135f62698d7c9b0713446c145e983be17a219cc31d06710cfe18e833e82af10740ab420183ba0802117c1df045d13b626784ec89d7133c27544e9899e13a2273c4cf09cd10ce20b8432885b105c2164431882e10c21bfc32106fd0cee18e833a867b0c7419e43cd89a20f32277c4cf09dd0d5618f8354846f077c11b423183be08c211ac1df046908ce0ef8232879f13441e743cb89a20f2a1e8c4d107a10f4e26883d28d77134c35d46b389a61aca35bc4d30d6d0a6e0f0829a838713540e141bd89aa06f26b4c4d51ad106fe26a81be838313540e046b589a61ad235cc4d30d713ace2388eb28c6719743194dc583be37126bdc4711af535c626a8d70838b13540e24ec587c616446a34ec38b8e164465a4ec186de0e2a26cc469098e060c71e84d89d7f0dd41d94e3582de38d275ece610cd13aee0b982b89d73192c32285d68b43168472f4eb780de0c8c1b14eb588422dca759c4cf09760ff42744e83898e3a0a722c4cf1c89383e2638e0e9ccf11ac25b8e6689bb131c26e4eb18cb219a2757c3751d5b12ec1f583ac9d5713340b781a89bff37fc18b4ea982b238b2753c6810cfe143a752ce3d02f91d1e33e8e148df31d1c37c4ea3897a3932750c4bd1cb53a7e16d8a109d3b19ac3d887cd8f9e132c3e686a88f5f133c70247298f5e1ca2182c67909960c1432d86a89d3702bc5fa4e4d899e071c7264e9989a6176c18686b69c5f) (ReplayFast.packedGroup 6 0x38643b5847f1dcd417e1fc84e90896113c1e6849f037941760f782209dd311ac7744df588d637d2721c57f1c8525262a38948a0b711ac74b4ee188d63b821a3c31b068d41663388e129fab12ec7ea4fef81223fba0f4c1d303d12dbe2368b6e8cf319e417d8ee69f671a0c6f24633853218ca72cc4b71cb13b962e78fb30d55026625180991dc91e9e1b787a6a0af066426a86830986128a82ac1990379414e67e823d1a2941463e88e0b0d293ab618e83211d59413e23684b91c55350618e831f08e2102c04183629a7f34fc68985f31a813dce250869e982b12a47b94c07980e3052826c4430351078e0f1825918150b1616284a2a0973fcc138503d8d061a7a7dbc6830945227e44e83d7113d1d8e18e83210ec53d1e25483d706de3edc7a34f4587f63b36190831f1e89390e12f85c481d303a41be83cc9b0b0f9c7664b6f897210b22c0c5430b02143a182ce0f1c360c125abcd8503592d2e23c84871c852cd659a824d04b22dba59acb4b04a62d5a1a0c04d0a560d0257fcb3504a22bfa42dc85b10be143a59ed03d16312cbe59e8259165d41260f081df05a93dae0488f6a9b5b07546d650478efe0c5a822c01501ad410e09981cea0830244117503f9bc2400a583c62704512c0e81f8b07049a2c0a81fc25704a22d2a818c037206140f612b8b5ca077064c755503980ea40de368870ea06b13fc2e25033806e0224818c0b5180940be2e78a7aa05b173c4bd502b853a0b42814c05700e9409e6da9002a04b3b1c11040b59efe02d2183ca3d13d20c1c52f502380b24042810c0ff01f1407e26884d30bcd407628b85f70a6e3e840f3501b8bee14dc2ad501981fe034280bc05b20212e0680b8b8109a61354189501789a6135480b8a3b13ca0c04514501789a6405c18482fd14bd405e26984d513ea0bfc4f4501580b607f2809c6bf03f9404629f81fca01f17b47fc500d80b6402e29d81fca013025c2f45007831212b40d14f4788c23d1a802c7390e35400e01b81e4a003134426a82b3812e019407e42b18566110c1584fff806230127fec57f04be379a719c5790a9a18347194ffb806e30127dfc04102323efa7fcc5790b813fde2ec834f07953c0e25f837507da16bc19a83ac8b2f130c78145118a22165a7fac0650d753fce1188237012209da7f8c57f0a5a098c2e24fef84c2012c06b4fed8982130c6e04feb802a008c0674fe98a5614bc34d4fe79fce333c12b8c269fcf09341288c0e9bbf377c0684a7191aa02bc5384fe59fca331412b8c1a9fcb091c1208c0e980f091c1208c06982b305412b8cc09fc704fc7f0cbfd04ae321a605cc0b048e095c6614c0b982e09046054fdf849230527eec11d026e0f327edc011004205a27b9c46707c63dca431c86310ca397a7eccd0304823372676c1af012a03d200ec01d003e397a663cced0482331a7ebc2c119f11b9637287829fab0fac2734fd3999e303c12a8ce084972ff465a824b19253dc67b8866a9fa316141184fcf9aba1f240674fcd802a005c72f4f1d8a9a3c72455c8ab07ca0fa44a248ab915e0f8c4554fcb88ce13722d0c67d0982168235cc6b70d72197c3424fc98952136a7e3c4a907c6136a7e2c0f301e200a27e1c04d1f7d3f060838c469f7f02340684fbd812203423b7c76f0ab507760ee81db0441013e027805308593eee27b85e48d77080432f854d0d75168634f85a10d393d9e68d8135184d3aa63b88e3b1d5137f6237842b1bfa18d40ac8f669f7307540ec82b69f6f3ddc3bd418188d606027dac46d097213aa754c46b1d52359a7d9c48307793aa675481809ecf19647b34fb1891e124416942cf86120b3c6b04faf881a3eb62b483688aa315441004fab8afa0dfa7d4c46f06d13e9e11985850afe18823e4c049009a10b22d0c67d0b421f221b5c1bf038607040bd836a80fb01f403c80289eab023407b437187220e541b88f55064d3e9623484dc9f47020c0a44fa18ab61ce43884f9f893a0eb27cec19903813e6e227845b06cd380e6b38e031c1d3e661a880ed07993b5e2aa8ed69ef7145c6028ddd03f93b660418f7a837f06540bc81be894f129c76c4f9798e20c92728c1951ca13e562df869e9bdf118425883e5015e136c3bb877b090a1d5c6c683911bde109a051c0ab01453e4e2ad80750f231b443c84f91832a128a7c7c3c708213e361eb8f8b86de0f027c4c5b50d3d3ca679486fe9da705ec7694f8389763e0a711c15f08ca06247114e718b6a39c2732c63d1cc93d9625d8f649f0f11c420584ee9d1f12c40b98e8e9f0b16d434d4f83880a13b27c0c471081213ba764c6571cf1399673284229c4705dc7118ec89eff36d436b4f7d84de369413b4f7b8ad210341b24cf38b6a09da601cc03049a090412b8c12980733cc6018247197933ce11e825118013096612824719e5151e23385469ef305bc7118eaa95db1ab44a3ce1b09b5151e231846b128d15162a3854508bd2506233846b128125264a4846915d93dde3ab83909eaf14947ab470b8482093467a42f383ce1c2c1794f758cb61da63b484da9d7b05cc0c046a98ce23af43544f738cd23dc670184da9edf11ac3b88e3b0cd6110c0c04f6d87ee13b27b5c26503093da6116850e9ecf05cc6c34f65880613b27b1c47109d539866b38e6106093d865ef8ba1021a31027a5c34907e60da277fcf4b06c1))) (q (ReplayFast.packedGroup 6 0x28f2496d0fb08ce421c55c892d153243843be8e3b0ef236bc0c484ab099a05bc7a88ac522022b6459f859107c632d465684f907ea32e456886911e4924b6843892d12192a66843890c925b24b455c846721c21df471d816f030606243bc8daf034e015c74482f50f0a05740ad80ff210e0aec23390e10efa1dc403a86cd0d9e1bcc3848a990cd219547829066953318dc31d822903d6327c14e8c86925b2ae48438a9905c624b254ccab9210e29440b7878502b243ec237846721c21df471d877b0eae1de46d7908722020b8c55583e3195a0fd45538a99064618d42184aa789562aac553859107c63b02880c18902de069c06d818300de10340a4828b21ff0bac5094ab9a10e25d249ac9351ea62ae287ec14101660a1c50950fba10e293a54cc995125a380c54c4f0989663c2287cc46321ef18f475850f582de05dc4944f1f9e3e0eba862d0c511ad43c61a3891ca10f421c1a382db1309421e8789086a1e70bf40bb8e00a1e30d1c51c891d1ada43be6ff86fea1c710142e547ad89e61eaa321c6430f5a156a86dca7b01c2235a843c34713093e1e20383b0868f0ba41a382e91f0d36e616e846721c21df43b887790e5e36bc6dc4f8785ba119c870877d0ee21de43978daf12e236e632c82fd02ee1ccc8738d65057219ac0d686370323064402d853b045236e40fe46c785d21b1a6ffc16f21b50d1e1a3897e9323069c0c180db210d22f61ba83ef07651f1e25d840309d10d1e1a382e91d6625da1bfcd5d06fd0d1e1a382e912f10d1e17483471f0225da363c2dd12e50d1e6ff82dd08d612cc1748fb50d8e16444c889710cb20d1c45e863d0f8e359a4c8c2e91bfe3ed43638f87132141b6041814aa0770bf44b849918b2211ac259898b05fa0b9c4b5899103de40ea4c8ceb10c7a26e2460c7310dfd1b1e0b784b3099a274c4c8863d0cb241b446089bd08e2102c36350bd80ca03d2828c38b217a1a523e3d0510f8d37fe17488ee89cb13942ed83f7091a123c1e584590d652d2e23383010cae05bc6ff8b4b0ef2438c6b950ed88ce4382875c0cb0295418e25d83eb20c63a62872c40b0b950cd619a904e8e6719640bb82b50e6638a438190e4a1d302340a550e79d621ec43dd8daf1c5243966b290e388f61372870c4ab09b9437e17e8a389483038452050dd89060e2a6cdcd9b115127662c889d89e5335b432c8f28a1b7196417e87309bd30dbc6f450cda19a128a5e8cc2717a2040462f40d384c2034a86cc52b0671435e1a483f51029435632686470a1d434e1fb87b4a1a30d241f884711dfe0d842978eb70d41433e35f86d69b3f367c33450cd8d1236ac16990c38b120dfa837c68b0945414624387b11b5e35926fdc3011da137d631e90509bd30f6c1df472d88da37a2240c47106920fc41b14347a0da05bc23584cd0cb20bf439890c320de1bfc15c82b51aca06b402d8627090206440708107045237ec6fa872d0dd214ec1a3876a9bb30c7c6ec50cb8d2a120c1c94f0b84f6288a378c7571c163c2a363c41508d61bc433483430d8d43261918b6ea16b3a9c85a4eff87e20d242388eff20e13ade295852306c11bc623586690f661eec6c686f108463adc0c150c78daa1b3a861c16f2185431613f8a8ea187196417e90c18e6242fe39f83169def11ac32b83011ded13962ed83f71eda139427350bd864618d482750bb8ad2187a85cc5b51af11cc63b88e3b0e62416c6b381811bf60ad415c8627029a42e2389cdad00b21c4a85cc2291b7236b2393c7150e4e08a26bfc3f51afd42de33e8f88a16b1a7c34e86451ad542ce0418368a163295c17c8a44869f08041a7854d07a5426627a90988a8b15142b54f0f88c63c3a857c08d215b018407a50ab9c321ab278dc0531e3542a67f48338a14f3cf418482b49def19a43d88daf1c323bdc75550a5813a08da851c24d19c10e560ed81df04dd0e3e1c78477072942861e284a2a13f14ac2be85c0a13b00fc29083270e9e1c3c0f5509b8afe170284cc4ff0b81425e2bf82369f832edc7e08c9ca12b1a4c6a75093869a01ec1b3509181c20efa828c67120a1423e13685c684d309a42e350818a5e01346e044f989f24202846ccb7193a17dc6585051a0a23b42845c26b0b8d112622484a2a11314a4295843289f313e428385c0a10f01bc0a44fc987ae3f223e3c7c70cd1034e04880d2a10b08ac169508387f60f3a840c5290ca5384637f8e10a0ff33d41268cc4a0fb19f434f507b83ea09da2d2c5a50a1d41e668082491a8d41de1a480e89b57134c3448dab05a541d62548fa4a0e7003c00880f4a0e311c41f88e0c9d173a2c3354dff9b5e38646ff506d85fa05bc7748d670f621ef46d7874520d941be0b787330e5e1bc4381873b1bf641b60d68107062d064e0c982f91c0140ee32c816f0f621ecc3dd8daf0e5e382c3788eab056a0604243829102b21a5431a82ae9eb3159c7ac4f77890a3dda7acc47107e20d241b08369008e3d626ffc3011dce121c75542fb85f637fc33c4d7585f205bc81d8d751bf541ae235866a8f8f1f1c34a50699996090467850678cb2195c5524d2d87ae26da40ac36906c6204e2938dc08cdb34041608d2c8ccf204c40a8028886f199c21b866c9dc70fd4771506588e20fc427441c383860704227849109d1264e17d82f71325418e22584e89f4710347d150618996) (q (ReplayFast.packedGroup 6 0x39b62bf857b05a538d61e583cf06a203d2710c24d04b2095c61047538cfa3882382c65b05711b7e2c38230887712a41f284de87871b7c74243b988760ee43a943c187860f0421f8ef88e0303bc71a81c7091a12441e6845b03791bf63bc8e190cf21df432b817305fe1cc20d3c36f07b6038425a80af0312069c38286fd0e021d5c3708f2e9c931a243594e3f858617a26f3c68f1d8510d62bf8de687bf12b426e41ad87be06b43bc84349c6b071c82f4e1f872e427a6e9c589214937461618dd11ba608da704c4171f9d37fe311839d0c3934b62a68df688f705dc696443581c20f7c6ff829508f611dc21a81ab0ebe4242700c09721791c160708705078137fe1ef84df035a1de26dcce3f05291aae6d78e190d561ab4243904c9aeb1a0c7ca4be797ce043462b47ad8f5a19026b1c6ad087e3b9255ec6e91c7636bc3be8d6291ef23dc55e4d639f4a11ec7554d2d8cb635ca651c52f075906b63958daf01c206b40d584411d1919862a486608ac70fd483b455d8ac61572069c04b01a52f4e0808bd2888b036c7c64191888a06422aec55d0a1d327e3378694988710647a4477f8b6e0eca399c3e905291bee85587788c8716cc1ff83ac88eb16fc350444588ce05dc17e877f062e36e432c827d088a137414a847b0c021bec6b244458cb205dc3bc877d1b5e1cbc3b88f19035a0ae433582f100b614ec80987348323119c87382fd0e66189c0bb8db90cb213340c884dd1ac611ec23a8d650dfe1dc4222866b0a2614e4321419185fa19640bb87790efa36bc39787711e3235940d682b9032219aa3a6c16f03010be6373874c85270be4149498b882e13441ba83ed1fee262a562c4d11cdd0cde19b842c956f1a4c6a34aa18ab60c943a5878e86e316441c7831906e12a6e2688ff71269262e781906e926b143c3458e4891ef0f7455b4799a02214fc3cc488b8aaa180a0c9c88b11ee064a3b0c15f084d0dce16f8aa883270dcc54d81930ec2293c20080830326262c49a8e0f14ad262e0c98a54926b057c258816f03121de43bd8daf0dea069c75c81a28ec30dcc0c987611316293a1b9c37311ef1d8425e8d9d0326293a445c19312190dce0c98373121922266ae80d686e705bc54d819318860dcc5638abb15ae020c0af8c9f1e222a821b9c46b02de2a6c0c4819301fe383c3bc8daf034e036c49a88f71c1e1df471d877b0eae12b47a8878503062b1456c8889111605740ad805707c601d436686cf0d7a1d2c0538373071a0e4428c83269887064c3b08c43158e2aec041846b02de1e540ac8e87193f12d40c486e90dd636bc37a81a70346036c05090fc98871d840b78193149e1e14568c1590f292ae6716843308de36f2558c52b1b812a6e0c9897494cb324c1248cb494c71de46d78d6d121128fe22583cc938f0b6c52649bd8cae26f433584791e5926f632b8e9c936b057c7bc477785b6242a215c1590eed0c3670f8d6c85270bf451341938ec2064c25e8d9d121e1d84186846b032612f46ce8293085625dc0c48f7902b2057c4cb8a6288570c0453442938d060aec25e8d9d0d1e38144a08fb51f0613b434e869f089a0bd4854840f0c9a0aac15082a90d66329c6358c9f190e15e401e852103d61714383870d0e1e08e437987370e9e0a4c1788e23064d0c363b0819302de12f46ce830d157210aa186c761032606941868940932f193c39649419c0a113472b47878c6a1cb2215c9971cda270a0c9c42b122e064c21582bb12fe06244b58a32832710ac48b842b21621e1c0b7819312de08e485880ff034a020c0f7830d18fa2ecc01881e50e1e1b4403a805900ae3224621820b1e3a328480e8ca28327064c7008189133910ae4a0842b0f0d2666172890688571d8421587791b5e24246b688ee91ef0a347d1442b88ce1dcc6b184dd11ee12a4327842b11e926460f081df059925063c389410ec2264483a87731ac625f44c5897893230aec0b784670efa38ec74381590f2a37fc5188f5112e125b67f48dc092d743bc6b2494182de1d844b582f91aea0b6416d8e09032638d40378daf04f205643bc879520ea358c4e3894112d925ae3b0896b20ea1dcc6b189991336262e327842a92d705bc23387610efa38ec74381590f2a25cc7a88a429283100487548f38c9e39d23c3ca650f0e2504487816f11e63d444bb48f38ec223cc4b58e8905fa28aa4b5c16f137226f432784c11af226442df896b04fa262c17e9046932313043278d790b1a26d483a84a907c61de43bd877d1b5e1d5c71d8e8702b210cc191838b090a35944c548f382de23cc6b18f510ef236bc704899691e72d2c0b78a3f05b2382416d896b1b5e26e44e187790c9e130433e90750d4216fc4da47878f0e29944878d630efa38ec0b78e5512ed1e1e3b0878715d626ec16d8fb315611e1e53189410ec213043c383d5052a1de46d78fb311e635b416d8a9a8f0f250414687870ee61de43be8daf1c760624487816f13211e1e3b084c10c9e1e1c2d98d7911e52ae616d8a3e91e723cc4cb8b4b05b2270c85b896a8f0f1d844da88f31696270c33e8fb30f0e34b46564aab8b6e0a2c13b4a999f32371a496c52b0a5238aa3b0ca99210e24b452e47058ec21c140d3492d957205bc72c908714aa3ed48438a571556421c55c892d15a205bc5fe81a10f092b4606590fe9557421c52e4aa785c6) (ReplayFast.packedGroup 6 0x10b23f8c42117d9129e0af84a68ccf209441b883f0cce440c3f7c4c120cd199e3f5883f0642106482b866710ae21243f78847105e212442b84671f921bf43f447ef8642106482b8467114a228c7e4877d1c76207c4398f110ff91fae284850d0a0613ec42d9101107d1f8e2108c768f6f07447ce46678d12310c252885708ce0c7426e87790efa1cac3b88e3b0fd6199c40888070f6e1f8a333c6891886129442b846709ba1fac3be87710fe2005c0138025003e207440390f90ccd1fae3f587ef0fe21fe23f7c7eb05d21fba3f5c7eb0d12310c252885708ce13743be8e3b0ee21de4395831d1096204441787b79ace1edc75e48118d12310c25f830b03321134227846f1c6207142e680db11391fae3448c43094a215c23384dd0efa38ec3bd8d8d0fe21fac7888e6710dd1fae3448c43094a215c23384dd0efa1dc43f887f921ee1faa3f8c68918861294185819910ae119c4248f070d6e11742e681c501b613743bc872b1f1a0c8420c90570d12310c252885708ce13743be8e3b09822044450886b1e221fc244ec849113e3e2c44e510781c21f727dbc4cf0642106425e8fb6835706240d55105848a3262881c85f22030ba440250ff8c1a30cc0818d1a906f42c441b50fb85d243ea87ec2e905ca288287dc5090a1a140c27d885aa1cf11bc260831d21cd43ce18e8a17942e2dba877ccef049a3302875c27f062d439e3278e2aa1c30c74866c64f209d43060e38f82a16342c441f4163880e032c0b150bf881e071c2e541e396de0ab482740a583c6029285ecd7b110542c616d8804a0cf1a0c621c4d50332310a82fd05f20cd42ae24c849308bd3dce2488f72a15312ec27345a58b6216927e5c4bd09cd3aae2898c78972b040c5ca4e3d801e3aaa3c0c15f0f0106060b981811c7a3f2a3c5c2e3151507560ea853f0f1539fe73c81829ac709fc17f8d631cfd35be0b9865905fe0bec86047ad81b635ba3b0c761084a14743d650a782b21d3279ec1771e7a1c126eec1a117e9358e70c872b0b9e0f846b143bf81c209fc0d38441077d2fc65f98bef0436081c10c8bf717e22e546d68ddd1ffd429618089b48edf18fc31c876ea14305bc0d34f9189ae1d72712c41d1f21174e7128e548b17174c2c5509f88020eca4dac18908ca26d24c5c4bf131542561f98f26a12318d43a9508988061ed2749cfb51d261ed2843c5230c16170a574c38515d117162bc860f0b89421671a80f8a0ef0f342f54de3809a378a6d8c53b1b61375638b8dac9b63156c8028db0991b0aec14d42458492091263cc03d1ba909161228c79041a094c6465075810a41be00c80ce960f04dc147414d829a2c1a122c2451925419e63c82491905417e12c8241191d37c630b8df0a09b011c19e5047848e324a81bcbfd193a08fc649501384720352754c1731d511aae18086aa9c4711c41f88f4f1e4d0c9e290832718e207a2039c06501ed01c603980708ed30bf4711447788ce195c24184770ed11aa6231863d0cae1aa26bac4c31ae910960af8424a02307340c9500786023a2237dc6fb1c1d1d8625887609feb0104042801901a13f0e258815f03453e0626084a29ee336bc7984ea5822a137a73cce3b217d0ed626185bf0769379e1cf8fc2973b0f1c2f343c38a7e15dc7b843bf86de0f0c1df4a1f8cae1ab250ec0331739286e2da903c942b148c2e04a119d4a13724f3c1590e59241e0c490f285af07840ef82d6918b2fcc0808bb085270a4c4f282f713cd0dfe1bf84a2860728f44f48303145106e60dc90a08ebb241c50d8a1f1426259c74f875d14462314761896b8616066434482d28ebb259c3ae8a130cae0b6c508896b14321ed42048a14942f0aac827496b82be12c473c8f0f144218d471c48c592ce2314509475d9f02284c6f389670eba071c462c9e305b606244b58a0e8ebb259c50b8a1d14262314147827f0eb93e066bd8a149bcf379c7598a149bcf379c7c08a149bcf379c51084bd1ec628526f3ca1d1bce285a7e9c133023a06f20cbc19703793f3e84a8d529f4b0bac4bf4ecf8052371c8424e158b5a38522eac5d51e4d393e26185bf1af110fe3958e190f8610fc3534dc387c6137a651cd6503120642605c4671c9d1f3620185b3097a1a7c34d87cd093a328a600c5af0a1d1b9e84484331c5a0ea42378f0c8673149c19f42f986b60ce20f6c2390b89074e12c81ec82c716dc1d840a99d9e0c4a053c10517e50296605825b04923002006c42103a6147418c80a7180a029400686c10ea21b9c6e180b302c5029605280a905f2058a053c42106321c1c386870f0d7a1b9c3a78163014e370a7d1c51f007607aa781c0331e0601d27b8c1fd000e075a7a4cfc31f7e0d8a7a1c40b1e5f11c42734701832a06f21fcc3f90e013cb632d90a6865309142b842f985f20ca2792c01b004203da78cc5f70bfa35521e0c5cf07813c0e81b81e89df3119c7b84ee5895a401c37a877b09bd1b960e38d9c822b1b9408a4ec3861606647828d7d08ba3bac0e24d439a8634842fa8d1a9a8717e42fb8d428e97015c016810100e91c5628a8dad064a1d2c38a4ec1812e08da75cce770e593aae00880f69c4338847e94e9d8616066434484d32199026604c8f429d1b1aec7fa817b03893a162c382348cf339d470d86789ceb119c14a43c18e5638641e04e6f8c7a3bda3c3c1590f0d)))) (q (q (ReplayFast.packedGroup 6 0xe041c3852705f22e12072c84b16b5038e425824f16b502f62f9856f0712166205cc6931715016e595805b034202e418a89748173212c1118b671dd6402411c82bb01721a3c17887351b6a400c5ad40b98172212c01a822316ce3bac11c8279014209dc0ef87d11e3a2d8c5ad853503ca1c4439c80bd070242642f687dd171902f638786db0e0e1c5c05e800703f902e61118b6703be09e4775884b014209dc3e880970b0a106c20c8451088e143c2d2882f0b7a14ac6c982af078e38fc75b8b7b16fa2de43008ae880b7068402d8251109600d41118b670b0a077c13c80a10836106405c8dcd0dae1b646da873720062d142a683b7109e143c13b82bb0a520bb415783151ba22d3205cc58503be09e420d841916362c740f2854d076e213c386850f04ee0aec39b852905da0abc18a8dd11641016e1118b67109600d412881df0b0a016c128827901422c6c6e686d70d7e02e48068b528173126424587d1044a09dc3508b550bc62d6202dc5cd03ca1c1c38787090e2e1b7436d8721164a0224081805b202a373405c8283050207ec07180e50a8235b41b783d90ebe0ef2427c54d0bd20064100484b965609440d081ef12cd2116867900c844b106c20c8f408447088c422823f207e088c11f808b083610741124035806e00d45934847882e11442238ab121b2011c1b44845853a2d6a111c22316ed20fe3068ff8844b0a6c15d82248583147c60242238932126c111829105aa0284160823f04f22cac0d0896903de09ba417c41b08323ce2412c5ed211d201620b8451088e0d9c1b4839f1e351fa60238ab08fbb145c29d855a8fa3150c20d84190a463cda3b1c5790bc91c7e02b810700e9178e3498a208a1b14345aa8249168d143612c824116c9112622384488a133dc43bc45038a06096c1248c128a0730841238cf089f713d427b85e2803f007c01280f4887b025c07a43df8bc637dc6f6431d8d9216720ebc57720461c7c0eb42c5858e0b12046c1991e69005e0138017011a0fcc422408d90ae0f7c41f801710d621841908027063e0f34046884f0a12143428184fb063a216c3b1884707ca1f743f480ef169620921efc01710d62184046884f107e009c18f832107961734284850d0a0613ec1ef885b0ec6211c254885708ce136c3bc8e19143e0bfc41743df802e21ac430808d109e009c18f83210796173442b84ab08ce251c778431d811a213c00b886b10c2009c190831f079617342338ef10faa38a41ef880481a3386c778408d802e02347508844811b009c00b84e510c2215c32b831f06420fdc1e585cd09f6217c3388ef10fa21f4c705877121e6212c31e84af0d2a163443384630cca155477f8844802f009c0468017108e0fac25d84ed004e023400b884707d60c7419084bb075e0c7c6cb843d09a2106400f811b19da128c41f88050cfa43ea00bc017011a03447e584711089034604680d1004d005e42a885f0b220e04046802701a2005a21ec027011a0c7c19085090a06178c1e580d187e22112046c08d004e0c8406888251c5e2112068c08d109e211401383211dc6036c3f4846902de3b6c402408d8a0613ec28488550a1a213c3ee83e9107e215c73a877d1c76201442287e905d2216c873884b1e2220ba00bc855004e0c7c19083cb09f63fe400b8d411089005e4238805002e00943ee80d107ce02bc6174073811a047c1e380728607184c7c7429385260c0a006c03b00190ee621e83b88e2b00cc38a483788ce26f2403c4af106d00fe01f88068fc308f43f044a788c2129a343c46b1d79162e343858a864f00fc193442588ca1092194c51b065121f61278ffa90f715e4843487980de287243bc11f1bcd21d608c90ae8bab0dec2ea486f8a3a31e2436c4bd1ed9027604e90c290d73b3401348699e8a009a433cead004d0dc6259837090cb12f486840a38632028a424c65720c120de2318e64903f05dc796481d833a36aa40cc0cb1555190e2618642901f020c7d7480b897a3e22404c51700763e840f248078a423e5c0f447ed809a0d041d48fa906790cde25f83368bbf177c694436b83be0044012809706d51fae65b8cad0be232d23f1c5170482356c6f08ffe8fc315dc160822682c3392c22e8e30815712c405581610345009e3f58027107d1f7e2f08667897a286a0d3c4bd01fb07242764027804e069c25e883701fa1a0c7c485e185ca3e4207ecea1101d009e0128027034a007c07e8857109240440d281cf220e311a186c44d0f9d069e41b802710920c340d3884f0bc221b440386670fbe0f8417283bf1f2235d443546679a8221a22f0d0b110ae009c41b81a7061a213c17e865902ee3edc0c38d650dfe1cc43f441a7861a009c424888f1016224c4338177034e220c3f041a7834e42f4442430d804e215c2f0889310321dcc1868a348bc3009c42b846710920f7414a87791b5e20fc651882e804f42c440f866710f621940138ea110ed009e42b881f21622124333887b103a220432b87ed10122194870887902be12c47878635002e009c0b4831d0a12140c43e85e10b9e1f8a432c81f216221fc858881f10120ba443a481d901221d440e88090fda438443c886521223a3a40fc86f103d220e6a088828fc735643f18d3c90e71174783486f904a06647db87ea903f199c427481d85d221fa408c65902e61daa3fcce2b055a) (q (ReplayFast.packedGroup 6 0x1eae22781bc8eff058c7598a8a829f12ec3bf4027946e009c48d82e9029d009e0138a948ec30ba448140b38166233a357c0170051147678588d8829f0b6c2658465082a3a3c0b98f110cb60bfc3b286e90dd638ec3b583190a3a1cbc70c8d8d0e0a3ee40a782b48c830ba454b42cf8cb60b3a1dac0cb076915d616d8ab48a830fac74c414f8a82189c23284cb096210543b086410cee1eac35786f30aea08a40a7848895130bfc2ebce791e21162e17f890881f7196c2658d6102ee03ea1c9c5db1cf50c862108392803f29dc33e801f216e16d470a848d0642175c2c58e4894ef191c31949f196fe29dc6d340279236009c51b876913e1009e5248b831512139418580270d12066416b8b7f15252e0e5248a8901322a4a5a3cf07168e2a12549c2e915252dfe3448e169513246c0af841f049e12c454484dd0efa38ec75e8a3696fb3a0464e4765896239543b2842496f703bc5a3c65f1b252c6e43981d1024e29fa577c1d110e529f653e8e3094930b6c5244aeb8f9e16a472f4a85861635f253fcf0714fb0c2c22e8eee86433dcc824401f8642007a53bc5db004d292e25e907c9433140450c4a438bba28ba518c2e911ad0ca63cb8328943b0b6c525492185b62482498c2db1261286628385e492670b6c4994405880a42a24fdc2db13f528361748a388a970b6c2a549bd85d227ca48ac2e91239111654084451229162e72f822d0b15111652a8445137927ae3338f90937b27ac0c88a30888b2a0448a8b7b14320c2c08a8a55141a29f44de87730ef21cac5418da71e0e17342ed845d14ee11147774a19822a29545bd8a0d150a29f43b986fd146128363ef8a828eff100c3bf450981d601b217ec30b0f6d045608a8a7e817b02f47b14115922a2a045188a55022a28745bd82bb05fa026432c8173150a0bfc6b7873104fe1f4c4688a1f07f22d1a04cc1990d0612f4267830b1cae02646be844d08a6197c7ea8e4085fb27ac0c8c1890cb205cc6b282fd0a11045653f8915150228c452a8b1b032223440e8827f015e0f9c4838d6f14862834399811505ea036c3db89ea941b23441c08aeb141a2bbc0cc81611c960c2c0e0844f08b63e3c7a48e9a832328c432c8a5502e62c6c25a8a1d14860aec3418a7d1c1e0f8c26c8ef903221df437e873100de155417a82e513d606645428a191d1a0a1c50d4b7b948629525bcc1c710e5290e16d8a4296ef32d41358bfc96cb3ef41384b63a1d205225a9cc2717d6042c6194b4d87e213ba5a3ca8514ee173c53f4b458a0a142c2f24b21827e04cc61942d1893a127c16844f7891a127434e41f789ee16c40fb904a8e270fec310871306ea2c82389c625075a1c4c1d94b1b94fa26f64de897c8e67119c39949bd963626f2595c48f093a0eba590c3770bd52c7626185bf20f92c6e16d8a5495d3168c6004add819a41ea555cfe71ed61c2a1ffc3ff21752a2e6dd881895070ba45414a618c6a393a4dec9bd143a25f2510c0c31d29287654182e914a9286e815822094230e7c13b47278cea1c9c81149bd948624544be8a3114da130c5408e371c051cce3998e1d21d521ce4398e4a91831a2404cc19909aa0c2c78380991af9142616d88c083230bf40bb81910a121dca4b4c4bd09d91fe613b826f125a426a3e2cdbd0ff110fe2e78671096616441b7843f0eaa1f14828494d813a128a4a4cb6f073e1ed218fc31f051a01f40a448a39f320dd4451494788d22842466c49105a9229632c8ef8912743bc12088929147003c00c80d69143016429d8f92913f09045e2489d80fa088218fc321063d21562468491013d213e427885519e9224e877823d19911c2e83f870b047a333a447c88f112608f41298cc29127332c1248cbc911f093412c9068910b02446e28e850d3d220e34186de909702444254881812208d243fc3cb10d73bac79f83cc90cf157c287486187f6435242fc64f0d350fee31085430c490c7e18f83fb004d174e0c4816f0ba63f0a42dc0232089215e6128251047a306242ac247184d213e11e82511835140e281823d04a6094460b484b8082035a417c4171f010fee1fd83cc8ebf0914647473981de420a26dc46709b51cd626084328e4315e43058dea8e33008400980ce8e27013419c46ed84f2044c0838be68dbb13d4776430d861a1eba08ac3e9022a357a36dc5e709f63bfa362c4a109223e52361c0f11b0511d626184748d831964701905b02b63b8402b86c10d8a1b0c38c86d9829a36b415b45e382be1bb472a459985fe3dd22a5c2e91495151e2f885f9193108c61198f3f04620674251409988a60262046c30b011914d604b80f6883310645eb8c45020e325a20cc4190216044c5d044199762042462043d38c22184c1b443bd89ea40d20ebc08b0486075a1dbc45f024e2d021c3c4c307650c4e016871285f300fc64342ed94c20f94466428387ce32b2140c2e91515093e4a4854708c211944a642239e56003c7aa41fb8b6e032c1d940e58b222b7200fc31f004e21a400f85db07a5038e2a58354817b3d0c0e4405b85fe2a4201ac84b006a038c07281e50e221b2402d80bd00b6212c01a80e301ca088c5b3849908a61acc0f2870f0db61c3439b8b2b0342373459281fb05da089615d8da483f70c545a08b7f036e0c4a05ec0bd171a40745c840bd882e2e445c7851b0be615bc05e85991706) (ReplayFast.packedGroup 6 0x3e400e811511f242440d4418b93ea016e16d805b038e03e40c5894101f212f43728d80831703e402d84bd0dca29a20bec2db01f212f40be805b01f23a8c3ef89fe80b7075402d82db003a111407c87530c6a06a4485417da16e1782038c3e7015e1cf439f86f50eae38ec7b78e7302fa155c242818b031a163c03841d580b6271a0d4c4b108f2009a0b6d03d132235aa02dc0f900b605b47c8851d04f609f446187d911aa068e18589f082db016c0d184b101f2009c3338d9b02be0cdc31a875312062a42051c6591b3d016e2f080a3034612c407c84bd004e199c0b6815f066e18d46bc875311b2009c07c868302be12c419b863508ea1d4c53a858d0cce28ec05784b11e2205cc02d86eb0bc60f9c7bb416d923e026447c40a381f21f7c05180f9034612c4013816d02be0cdc2eb86350ea623720b6c8b10132229a051c1a30bc203e4258802708c60c5c051873d0e7e12143ab877102da057c19b85d70c6a1d4c51d416d81f2199c34184bd004e06a475886351af21d4c23a858d12a229d405783e70721028e07c84b1004e0c5c39e873f0dea363471d81d502be0cdc7e184251caa18d431f816d02e21d4c05185d710e1075639f87710e7a1d5c37a80f90cce009c2318683097a06a475886351af21d4c23a858d12a229d40578e7307ce10841c741a99256026447d41a3803a111207dc2cf061214fc70887710cae118c33480fb0c7e0c6c02f81d50e3607f207cc0f90346007418082e90312009c32b844521ea105423189b51ae606a43fb89290cee19d437f82cf061203ec3b8853d00be19a40fe863f03aa1c6a190c0af05fe12c401384630cae367c6d083170c721cec39e8e190dea1d5c7098a1f090e120c28883211ce50d16013815f09620cdc16d84630cae0bfc5448f110e621b2c3e987bd1c26287c33586770bee14dc3b741a385d203e435281a3068a27cc54783f9038e179c8178cb6868b068c00e84450962009c23182e901f2195c2f689f310b2217448e83f902be0b6c53d8f0f14720bfc78881730e621ba436588490fa61ef41a28ee720b619dc3b741a385d203e40d190c5004e1bec48e41a38bda009c00e844508c60ba407c865705b6216442e891d14720bfc7888e8f02e61cc437486cb0fa61cbc3de8ee7143e1c1433586770a7e1dba07cc54b01f2062417481a321be43d40d486ff1c76247416bc02708c6057c74340f985d203e454b88d716f227ca07cc40505d20b5c0d280ff152e431427280f921b60724623440585d2101416b464186f23c7a16bc1a30c820ba42a589f303321a2418582d712d6023451c85e1045608b407f8299052e24740b98765002e299c1918f5908e2159c849853500523bbc0408f9a88f3057c19b444395d20eb219bce0708863c3a0d1ca83003b0cdc01384b908da00744cb81590e4e068c23c865105b6289a328c65708d635bc17f8ea91d7a1f4c36586ad0f7a17dc8354479803a28dc4e383379f6600720d1c7c10e4e1d5432889ef05b61f045238337004e1d54393801d132e059c0ac84b908da193c71587c11af20cf451a86e51d521bdc3e98e1314e2121c23c81a2866f0b6c00e87c1066e291a3aac01d0f8228dc54847278eee007432784b91af211b47158a730e4e292451883231212163417f8911096a23e40c482cf120e3bd423d85f90eaa4372539c01d0c9e393c2f04727803a193c25c8d79149228c42368e2b0646265c0b381590f820cdc19e86e51b36162c18b891111521c9c39e4a49803a28dc48f433783320cda518c9190f83007423684b91c8a396c3e048679f0a17823e0c64f1c563fa43e0430986123cf2181c0c310cd04ae0958302943b39ac01349e78062394a212c4b1084921f628b887c8bab0fcc2ea47738ee6009a398c1730e6126f630790fe877f0f641df41b989a206e2408c46b102123167b088c5020e2e5200ec01d1f690e366ec8368803b0e3448a801d0ca226f21c6c2e91472071c013801d122a0ba425c846d05fe3aa439f86f70fa61d6418b8e13090e11e424188d713ce29cc0578e7302b22dbc39683230c6a0e340898ee893cf37f4533401d85d2007454b4651804e11ac0c48ef7060218d44f38f78833b06741bc8934803b0ba400e84e508da39147498651143921a60818bac8ff3036c6f44405920e28e200ec2e9143a101400e82e9151e0ba448e827f004e2a5c37dcd6f147117762ee8e308ca30664344830b10d1101651887b5097211b42028f43027e04d43e286510b8e38847c84651897211b43fc401d897219440e488c10616066434484b9082e007456286fa8ca3071c50682e9123a12e423680271d521bfc6b689f2804f19440134a378c9e1d4a434c4b9082e133c251809d05a5194651b8a92863b0c74388437782b243241c643378d06105c267864f11e61c9482743358972230200ec4cf0972105c0cc868909460ddc1bc830b05ae310c23683371da600a477780671b3200743288334866f059c19b4867880e36da013c027150101f6185868903320b5c434896b011a08ac1168297053201f42b2c2d7143615944334a379f66292248dcd6b11e5240e13f88d8919309fc48341fb880e07ea393c3e71e251bee7928d70856b0b6c464415b9c1e1df471d87791c321cbc234865b05fe05cc74187051c261bec15a818302b61c9a467c417125a36fa198c3310861))) (q (ReplayFast.packedGroup 6 0x5c60cc8e4b1dde3a340e88127143502a63f78a770cfa105c32784c111e6246c72785bb0cbe177474e40718cfa007c7c28de50c6a06a4222405f817a1a3c11c801f004e11ac03884ad0ee61dec3be8d8d0ee205fc51d8a270cae2d2c79d868320d6279431a805f015228d47d9869d088a12345158f5102be10940f78171128e37bc4638f03050e38bc66785e70bee338a054c2390d1e009c00f87730efa1dc42358a3b1e7618d402f865720d615545a589e50d061dec6c687790e5612b400e85b511e611147a8815f084a05ac2208947064628ac0378365081a0fcc0e888c7145e35a43fc80a882ff1dcc3be8e3b003e056c788817b149901c605e801f003a2a345228a3300e205ee7d98444817b28340bd87730efa38ec3bc8daf02fe007c013801d1c0635b4770863500de0ba40c582f5002e152c4f986890c6625ac0cc80bd045a3a3458d85648317007c3b9877d1c76009c770806f08d61dc474b855502e619643bc872f143a0ae413c81f920b905fe174817b1472007c0ad8a9682fb0b944f140fb8bde19aa02fca3901f6283a02ec05f00ba21220bdc01d0501045e06a84bf1c1103ee7278a2c81bf004432040a3885e36f200fc999004e007c06f80a30ee61de470c858b143e28742fb883681bf037c05187730efa1dc43bc8e19004e119c00f86570b16302c50f85cd123224742da828b0cd6155430f840d121d037e05187730efa1dc43bc8e19004e119c00f8657047200740e8858b18163b9c50f86770cea247448c89090fca1f9c2da8eb10cd614dc289851103de13cc64187071b9d007e3bb801f123e037c0bd8027003a045c0e6819301f6007449388c9115905ee47c811792d608ac34481992092023418585ed004e3a3414b80a30ee61df43b881171212119c32c866b002e15540f78175850e227208bc96b0456023400e81d105fa366c0b08e4b08aa05ec07b83c70792415c4558c9704ba2fd414f81a118d1037e00e801f0bda037c48f8761017b21cc53f8f07150a25ac5bd81d0803f02f400f81170ee61de46d78d6d1241045e00e8930803f02f400f80fb94c61dca00fc0bd01be00740d2894f003e252a06fc027003a06940e690f0817b245405180bd01bd03e6191873481bf24cc3b9877d0ee2009c2338f850c6a3ac449040bd922a02f4482801f120102f648c8683033241240d1891e8147007448b407794fe3c1c542896b01de197c11685e480b70bf4725816102f6176c29a401d804e007407c868f00b613340c48077088a105423184b1014602f40b782db05ae26d40d485d3214a1d9437486ef062a18d431c85e1064636bc3d28753076a3b7453a838907060e143b686050c1215cc33d85570cc61e6c3b583bb0ba102f607c84bd00ee02f47a182db125d02f6013801d00b603e425e844508c6069471c863503aa02f2051c5e1003a009c02d80f900ee111406f8301136a028c23189330cae103c14585b50c4218942e685550d561ec4738866481bf028c00e80f9088a037c16d81a90c6a1d4c5598ea10ae9037e2f080a301f201dc49984bd081e42dc405828b0b6a3e143fe87fb0d02218203bc07700b6007407d88d101be231a07dc07700b603ec2f6801d022a037c18089b5121103ee16d80fb148e03ec2f082db00b601dc1808027034a03e4055880b0cde3b9c3ea8703148206aa07dc05b00ee00740be8115146a037e20a8301004e0624167881f08f615cc31480fa81570fdc0d3407783160ad40c685ed003a0454258802708c6062c02d8189034a03e425e827f120e0c2433e81a707aa0b6c2f087530d3e18d42c685bb0b5205fc43187cf0d6a173417a86050f3e1e843d48daf0dea363437181ab1e6202ac211842701be03740ba83190342045c03b86cd10621af2184c18b138d06360c580f9097a063416d85e1216e291a0c6c18b01f20b6c55a8ea11565062e0c58027014617b400e811508c603e402d818d0ea618d446381d59e52009a0c6c18b014617b400e811500b623743b488b08317028c0c585e101f21d4c3268683097a1a7c53b8d75031902f605e8924831b03e402d827f120e005c4158a2d15d60efc521418b80b6028c13f89071475028e0be8a3500b605f400e84450ed22462038c0270cae3c440b986e90eca1cbc18c8fb90689016e051805b00e217b400e811511f2208c410834513c9028e02d807101f2028c4fd8ea10315028e02d807113de0074222805b00e203e475080a311fd062e16d89fc814738e431a81a880e303e425e80710dca028c00e8445108621041a28a2a80e301c400e844501460b6c41a8831068a289a038c199003a1114051818d031601c43ed87d7068a231a038c0f90d06009c0d4863f0c7218d40af84b108c6195c35284bd003a09fc5448a2b105220b46bc858d0bc211d42dd8a2d015e0f9c0388e8b21d6155417a8eff0db60b4c517825f04ca173c61140a381f212f405186e5121d028e3bb818b1b3603e4341818d004e00742228463121e22a4484858b0bc2358c0518da1122618d42aa8e4f10c906360c6801d088a062c0ea418d831624cc0c580f9097a250c37288af004e007422284630d1e28d417f85e10472366c0c68a610145075651a885110a60d120c6c7f50fe628d4190894483170b6c07c801d088a062c07c8ea102fa24ba0c5c1a90c6a219a0bec7df01f1016e0be805b0316) (q (ReplayFast.packedGroup 6 0x1df471d8199003a1a142228a5f1c1e1df471d801d1452009c701868702b6302c31a869302b20bd45278cb51bfa0cc473685c080e305c400f8e0f0efa38ec3b887790e5e03e415d816b003a063c5528ae502e61964701905b0d0e3b8431a855502b201bc0af829100e20ada0c7c15b051608e42f680ff1c1e1df471d87710ef23864397801d1452296c0b986591c06416c3438ee11de2155433185cd0e46188c14283d5193a06847b34171803e383c3be8e3b0ee21dec3ab801d0d0a11140b88899154a2b945738ae31c06416c34385570c7618dc0ae8ac11bfa068456783e306e105c670787791c320074013815b1de217340b880ef1afe293a07cc01d01f228f20afc1ef055d03e60b584d7031e0c1400f8e0f0efa38ec35a867d05ae074421580f90d0e3c447018159088a18d43ca873511e611d47c282ed08260b3c6ee40f98cfa383c3bd875708d2007444a889711ce057c222864f11e6168423a858d15c22b2c1f486f9015e056407c838e885719f4234801d11b6057c222864f08ea2a7c37c8ad11539057e707877d1c761dec37a84a702be18d473984750d550b5e18286b50cfa007c707877d1c761dc43bc872f02d610ac35184450c9e130423a82d702e61a1c32c905b1dc205642aa806f15720abc14882871e66088216bc16b060a1ad40c7801f0d4611143278f850cfa11d447984c1082e11a426a801d153e0b5c51a442b860a1ad433e801f08d2063c0b584d5003a225444b86bd082e193c26085a111e611d45708acb05af0f8c21581ef050e0b5a35ec01d154605cc7a884448857028421586e6860b1ad435e8e0f0efa38ec00e8305154a2b94788868715822b4422246bd895a007449d89230eea24fa182c01d060a28a235ac2e302b505ae0b5801d1426007c33d817b8d4605ea355c01d1e222a7a351ce0f0efa38ec342c01d1e2228a233dc2eb02b5199e00e82eb0ccd05ae00e8a1305be05aa333c2df155d199600b8e768cc71ca435f86d88b1f05842c7896a8b2b17b42ca400184760002328c01d20750efe25c83be867b0cf46de464d914610fa320c01d13250b3e1d482ce8c7f1b04343419d8046067231cd0e30efd0fbe1ba83ef117a3e64510463392ca0074505462f940e00744b1462995ce00744f045e182b626120fcc0170d0901c60fc80708bbb0694808433188de0cc22ebc01d1451174e4348b9e82eb02c40ba45d19f7e2ff22b9c4af0ae5167e00e89728b37281400e89608b2b05c452f458f9dd63e722c5c6591d750a3e00e828e8b0f00744bc4575803a254a2b9c4b314d9159600e89868ab7042c0888b928a97043c5f24541803a260a29ec01d13090c0618089528a6b11144d4451f803a23ba28ec01d12ed1446018903913cd13ee0b784691db503561d180d4896f12dc40b44f195c200744ef44b7803a2232241c1790e0111e62bf847909c111ee1e2809c88f31a0c11844638b762baa21fc00f20dd08ce11c8232885f166c278859e84c302441308f5c884f232c212c01d1165017e02f8980819f08e40674423891e1a8a202c4911e4507060e881c087f3295c1e4c01d12fd0f0e33f8f570b010efe23687c4877712ec6bb43b5834e26c21c4ced303890e162a485ea870718bc85542cba01216146e9907681c30b2c318829a817f03844a9402d811200b205dc54108963f52001c0bb000602fa1a2c45309321aca19ecf1b06b61ed219bc71d07850c861f28a86863703fc07a431983be1a2c74242fd8af2183c12f84e104621a0c34484fb0b8502de2c282fc805b00b408080b686130c247bf8ffa861300dc6eb42fd84ba3d3205bd017219e02da0fec2611bf102d601880b513cd035609b826b01a9000628b853b0fba1e343c787170e1207f40008c0485d33e8c6388eaa85cb1d2c3c8855a85b7001c03a42d7835209ba167c52b1e190ae61e38d92856b25d44b982f712e10a7e4ba828f932625ca140c4711699075681689868357161c76040e1916603844bd41a98afe374c06c823681cb039456f41a7935e18f44d441a393ba27644e440e581ca2b1a0c8caad032627e20c6c01d096a12dc566418b84720a3a0bfc04120e905f61f7837515322b120bac595187105c652c85cf14a505ae00e8a3c82b7007452e40bd87b210fa054cea90fa5017e00e8a58804f007452d401f921a007600e801f004e02f40d2816f039a0b9487e80a9200e3d4c7448785088a0c540ac81a10982288c33e805f11e61b9c5f88bfb0a3e2fba05ec0bd004e05f205ec0a905ca02f40138e9e817b0b940cc87730efa38ec5c08027003e02f43448a0f1e22111487e896b1e7e20ba05ec2bb004e007c511815b141d02a6172875d004f0b6c013407183de0a24110405f803e18d432784a70889009e05e801f004e007402f867d00e212b43b9877d1c7605d451380a9088a3d447a9815f1b1605ac4f289470aaa0c2c0378170815320ac05489e514562b443a641758ee61df471d87710cfa08e400f802708d600747418e0303163a5c7888ee102b218d417a85550a26111403787350f2a11d426088f31b7a0cf4373800f0d76088413c828703a206845f84071802e02f402f80710cfa007c013846b003a2914519884d150e06444f6830b12d6066404680a904563a3414b84451e2206a437786cb0c6a1b843de8e4f03de3a5c537855502ea007446987ad05f9) (ReplayFast.packedGroup 6 0x101c424849d051a076c04f860b042e157c39c83550ed6030c0738144813f101c424828d03b6027c3b580c301ce084c0a2409f8b6e101c42484a1093a1264247828d09aa210406180e7075e027c0e282c50f8a37fa424c49d091e012c421c053075d21060ed876f8d5e0e0e153829d1ca10d563b78355070520de17382d9134520d628a8537154120ce49685c8906307340a3423984722202393c2390e4d20b611c8882905708e458346e384723722253c239094d02ce11c80b2802f005c37146a38d461b8a23ac23908e920a67be86e290472b7437142a385461b8a0fdc1fb0dc5057e0af86e280fb01f4371417b82f61b8a012c0250dc507de0fb86e280b708e402d458f8472163a0bfc23902fd10e611c8438904308e4425481f84723faa21fc239087d11e611c847890372c7437148198472389a40bc2391df50c6611c8318822f08e408b416d82da1b8a405d0b90dc518e631c86e290132ddc371446388c61b8a0c2c2390309053e0a786e2900308e444447fd84723b7a3fdc23910b5193611c864c8ff308e443547f7847222123fac23910fd0ef611c83bc8fe708e47ae4231847208c238cc2390e311fc611c904087bf0f7c37142238472088a2d2c5a50dc510d611c843482c7058c37147ef847237c23f3c2391e2d1f9611c887a8b8b08e42e247df8472378a3eecd750dc51f6e11c8ec28fb308e474246df84721b7a3ebc2391e7d1f5640c86e28fa7202c37147cda16e1b8a270c23909c11f1611c8fd08f8308e477547ad847236ca3cdc2391e551e5611c8fa68f2733cc3714791847237e23a5c2390e951e3e11c8d908e6b1cd437145ab8b561b8a2d4c5a90dc509b613686e283eb07d4371426784ce1b8a135c26b0dc5099613286e2819b0334371426384c61b8a12fc25f0dc5097612e86e2845b08b4371478d847225ba062c0c50dc507be0f786e2845f08e4117428b85161b8a144c2890dc516de2db86e28b8f08e42e345c98472172206bc23901ad08d611c823484ef09dc37145bd8b7a1b8a2ddc5bb0dc516c62d886e284df09bc37145c38472170a143c2870dc5030606086e2818f031c371422b84561b8a2dfc5bf0dc51e2e4e9801d15b1032e06586e28f0b0b644cf4197832e1aba3bbc77704a208f45cc477f97fa096c65a47779736091c5e243378e2e0cda0f5c031207207aa1dcc5850a1d005e00b83b88d47005c3514775802e3f12014c01700510fbe00b83ee8787005c1e146b9802e1ae218cc017063105f600b817c8713005c1c4416d802e05b2221c0170885067600b819c88c7005c2314773802e28823b7c01715d1169600b85a48edb005c86a476b802e3b4a3b4c0171d71157600b855c8ecb005c49a4761802e2a6a3afc0171315160600b85808b2f005c2cb475d802e371a2b3c0170acd1d5600b8ea68e9b005c72f474b802e1e4a345c0170d151cf600b8a248e6b005c6b5450f802e143a398c9bf0d522702394c4af1be91c9e6d980a48347280400e895c81cb068c00e80e48e3723dc55d45df96d63ad4594423f8bbe1c6c11f8723987a1fc4616471b9a1231b42108cfa8e272dd411f8b168e0b1c14607825b19c11c1612c87048e13321c1208c928e0b095c61c4703969e2d442514701848a32a22dac5b50dc51bfe00e881a8df7007440046c58d8a1b8a37cc61901490e560ef81db072a300c371427184e2223c37146f783be0784166883289eb13d47dd46f5891e3e7a377c01703be3d6a281c259199d09ce28182730dc51b6e36d8cf50492349213ac3a32151029613a80a50dc51b9e083811316ad1b8e4b3801d14251b866fd8ef70fa618d471d90a70e5902a605490588baf09e42eb86568db708f41298d048db31b64670824919891b6612082591a091b06563801d13911afe00e89c48d7b0f741f18a6a8d572ab400e89a08b9f226c44385cf11211a8e0ef8f688d2300744c1819312a50e1e0618379070d1a166a18d271aa218046a44663804e0fe22f8c0771a2634742f88d1e80ef01dc2fd85f51a4501de03b8d148caf34fc2fc85ff1a99175e2fb86011a89174e882823d0ebd16862d0824d04b232622d0cc7b04a6320a2abc2510a73096c69244c79c323b444c144a7812e3cfc6c884a281670b2479f8448815b02b405944759c4237cc447442b84b6351a051c2a50145104e84487cc8773130485a43718cae196451d410d97a2174c083810d17d50cc6234846b13b50c167eb8d2a85db25fc3c58a4485af11c440a42a39af6100c2db84bb0e2505ee1ce8a10804b009400c8011004205ea142c3dd07d222ea0cfc4b30d29063e78a868682f72644767417180da1aba051c2a3014610c20b5c3ad1ed60eba0afc1ef1031056e5a3896a81f3007455f407d96ca09da014c0291bb2142203bc5ef1a2d01c65db8c9d021a2ff202dc70b110a3f9a013c0f9004e05ec00f402781f2135c013896b00e201dc0e8805a80ef135c01380f900e22c6c0b5868903320c2c746807c80e303e401384d715de05ac07c8077004f057c2f684d700e2074400f8e0f0efa38ec3b8877902d608e4263801d0d0a2cfc2228027154a2b94408905b0d0e14e440481ef190d009e707877d1c761dc43bc8e190ef612b4263801d0bae009c701881120b61a1c770815b1de21a442aa819f00de293c1dc846f1e96294a0afc01f09ae01c40e880f91c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed41dd80f108060dd47fb80ff09760f0c00a80bb0fe6205c026844308362b14318862b055d02ee1ba84bb08063afc1d78185065e36ec601860f01750f0e1ba84bb08061e6c6bd8f1e81f303e44e043bb81fe0f0a07ecf650776072407e801d08262614722844d1e0e1b1c07ece45080625d41dd844d0976104c07e8f07154e29721e1c1c91ec90eee1dd897508061ed472283bb0a6a12ec72d83511c9a113420982eb127a28241568f0505ea26d21dfca5b077712ec72d84030f6a0d4417384130a790d460b18dbb0fa90cf619e8b4904a62d5219ec24d04b22db219ccb5f0d262d8205cc499092e02e42ad426396b21a4c5aa40df8976100c3eb816b01be024413142cb8122100c25d87d702d6098e02680ce81bf1f5c25d840307660614722847108da037a119c3cb07a206dc168410381e61da2033c3f700ce12ec07e40ab80c21bba033c06703920fdc055810301fa13bc0a7c48d147d040e04b90ad20e2293a053c103014e2f7c0888c40814f042c05340f5889613ba069d0130e0902ae1fb80ab0c22163c07e8097091a4212055c0ab07ee139406980f5029e025c839807d0e42199a0a7c3f7029e15d41e6414f87ee112c0e484ee81eb175c1dd40d38156019c1fb80d303de1f5c10b87f506a210f405488e905d622d2054c3ff17ae152c239406787ee02a41e180fd0672098c16583f70152025c0a783c301ea019c779823320e642b42468e350c2201f419e84810a390ce616580970152053c1e190ad20e2098c1fb80f500ce3bcc11980ab20e6139419c807d06020efc26343398596025c05483c3215a41c405584e50671131e00e865713710ce613c8301098d098e165809707ee02a41e180f500ce3bcc1198e01215a097c13183390ccf42142bac48d01f90ce627287210441053e19c82cb012e0fdc25d8375029e061475f43c38cce0a2c2ba90d307ee077c37085b50fa60f0c31046e189ca02a4398466785960fdc3eb87f50896199c09384ee8ccf0fdc16580970f2915d686982cb012e0fdc2ba87c1030a186a2bac3f7051615d413186248aeb0ce405484e505161e4c3984339859602a41fb8875067211c41a48481009a35ec7a490d70236439219cc2cb015221d41fb857509760dd40b5804d0cce09846ca81c905960fdc05483751c0212ec0b585cb06720882333c11b01961f048314575859602a404b8ddf023600742ba8193137d159600e86e111dd11ce2398ba886030074180898685970b2c1a4851c898f1594333801d062e131c39d42cb87ee0f3424682cb09cd1b8600e8953130e26144c186e10dd90b2e16580a909ca11b4398c01d11de1bb600e8983130a261c4be8e6f12a50b2e1fb84e51f96163c22585d905961fe44f540a987ee02a47e5886d088e112c77986ed079a12743eb87d28ddb12f426781af094e27ac76040a9803a260c29e84e501521aa600e897d130e25c417f86a88153007425c846d130e23bc05489708ccf00744e046578e62270a2f8c24d17450ba62f88109020e34a46378cc91a260ba468745f18be230fc62a8c5d18960ba462c45f18226093462644338be234521ffc3ff086517c612c8cc88bd70dd42d787608777388423a9013009a0eea2ebc57f0a4617222c7c3d1079e112c7a745718ae2343c1d48c1e8ae30e8c1ce8c1c806700cc41a456b8eba0b522a5c54b0dda2f5a2adcb89170e128a12acbfd196a095464e454b8dda156a1dcc54307711426185858e89ab10d40a24473821604145cd43ff82120ffa219cbe70226152a081cc9717ea040c622436d86da238c1f38a8686db0f941f188e485e30bc456983e111c50bc61f483dd11c107e638d801d03f107ee1b681fa85030a042b541e580620792177c2f1003a0bba1ffc6ed17ce040460f438d8f0a26b21b9caa9003a26721aac76b0a121aba18fc78d06e626aa156c66705590b8628c8570849f2c5c1288b7483f326ec0c3c3dd136d057e2f885d70bfa195a029c15f00a6101c17085b3051a061c0a28f87084623cc1aa418785c20a340ed84070b660e1c02983ff0e8e061c2508683061e0e220c3c2e108661d1c20385b300a60a341ff83990646076c1c3831f025a028420984c303f223cc350801b049e36ec31a8569071a20142249057030e11cc00e8027088a1e0449c447388e60b644b94473931226cc47889af1cc22652219c40705c216cc26186f505521a82170d0c105c10c7e02981db063d0b86170898505ce25d2170c2eb05c10c7e203814701860c7a1ffc04b008a051218fc483063d0d560418dba813f1f6c270405381ce014c2db818506aa027a029c09f097e014c219811b024e3e1c1398dbb0f820ffa219c09f097e101c21983a71b760a348364433880e014c1d8811d0c421f042e942e1803a009c56f405381ce03ac0ed816300a61dba0f8c01d0e71027e07580e7013e07bc0f881db0d5e065426a841d094e0a340f782730236174a156c837132a0b844d8409f81ce03ac0ed81f10d5e0ab404f85eb0752046c76c87c5086611ca3e2c16508e73d94239473985ce26122f5c0e70b6e0614146884e855b0ab41528e50813f03ac04f80e70b6e168c1198407051a17ac0fc839b109d17ae07385b70b4608cc1aac28d0756213a0fcc4d51c4a076c35787731085027e14685a30a5a076c24e809f1c5e3b642b4880f069607e42f58dfe813f) (q (ReplayFast.packedGroup 6 0x13f678c8d250bde17f4693443f89fa142c2e0843e870b415c0e4402d870a00b228fc35108f1066e25d84ec804300843eb80d90f1e066c25145158afe170a272c6ab05be0b644d741e385e2078a162c2c504b63f7a265cd3b0bfa34da263c5250b0112be322864b0a1d09261248cee894f2bf41288b3289133c6c7598dba805f00bc450447388d236e2226ca57004e25d21f5c62f07c6068a1aac44b06a90bc6128825318710a16142801d05e109be6bd8eaf07d61ed479041a984de06a40514443800e3c0a21fc1db03be09c2219c9ad134a0f644d3424d8866094c1268cd6887b15e43a644258d3e108634187d88827311c0828bfc8807336c12b8c3287ff1d3435943c384ae2c5a1dfc09101ad0eee09b901286a30d44128825716910ee607e83b38b0a15e4138429d803a0b744c2414d8266062a01ac20d03de084c10a8805029a00d420b8341049d099e2288447080242ca01ac2a70069089e3498af6829b0534588825316090536128825b16d900d61548034807b18547f8403584ce00f401a814d16ce089c5b94267806a0ee422884470422099c1b3812f202500f601a83b9053a177c5948b6b10de00f43a886d30776404c07f83b30106047c5799029163d0eee24c8417091609b435083bf16d90a7601a814d16ce089e11e81ee829b0ee47f740358772076c20d841d08a2111c109836706c60eec1ff8403006a2bec5858b05078621bc3e886151fe21d245898b670e3a15dc3f08713044e32345844035882e00d459481a11352053414e4403962a00d45b943ff888e1144109821106cd0f0e20b848b09321a8458883bf8d26275400e8ada8777111c228821306ce0eec10885de877709e41dd803516290a764cd82d903dd053615d8b7316522dac43787490de6053414e8b688777177c01a8afb08422c2a1dcc3b307fa10040e88b40876711442238363054b085c1b04245882e404c1c082a504c209145b38341166e08f45998211041e080c59c8af10e2a2cc2152c3b9054a0eca1dcc2e9048b09841228b3a87673dac5b343ad87c60fa445c4385816222da1b5cb5b16ba128a1a8cb05049a2c0219fd04717f90cae3588660864f2d9c1208b5a85d32cec12c8b2c850b0ba414283e113990c266b4836b0ed50c06107836485d30a1445f42d39902095c5fb42d198fe0964654417188aa114420e817080db112c227806c85970b2c124825919810b2e67e824119ad0b16617824719f90a961208b2c854730dc12b8cde83db171c2be84f70a5207b213bc7d7058a0362121c6f901bd08fe2bf852d0b9108be1248c3881b31f5c36f80d9045d07ee1268cbe83c714e461341d5905a1a7a0d7ccb504b2321a04ec09d1f5609c20cec0ff202505fe00a901282c70c2c7ce41178952370a084c243061102fe07f80be820f0c044ba40fd9fe609c207cc1df077103c60f0862d0a1d038e0ea805e81bf213c13740b38a3a02cc352801d0d52260a05dc3151a3502ce750853c8147388413b4085891e2332024c327190d005600a80850092232a042c4130092297405183bf097602140248045211214d405984af082a19c42658e6703120bac3b381fb091102ce0248974814701240518535217e01244f440a38092104c52e841f077e12ec0428049008a133c05180b30dca071c0cc83510f8e111c2278d6920aa0bd425382450e5102ce7648958814712ec024841301461b944ac82e313f1028e20f82ad06a1021602480fd0146021457240a381fa104c31440858092011400a80fd010a26cc475863902c6071c319816f1cb214d41958ac0810b012407e82eb13650126209801d130a0b9c00a842501fa104c31c81c70ac9011628f890c802b3d9420985e1002a00ce17382eb12e9005614481af01fe037c022840308260eec0598d7b055a066401985af002a03fc1c28085003601243da833e8093300c15684bb075e078c24e816905aa0a9442b823f088a03c2019c0450b4616bc20183bb082603f40598d7b055a066400a80ff09760e042f684cf103e3dac0bf80cf059e17ac0ce855f0066224c1108a171b463f6c36e82e905a2042c05d403388060eec20980fd016635ec15680450b4612ec26785af01fe0054067819d0abe066440f85eb059e05fc7b580a1070217b40f18fdb009200cc5eb80a301772ebc5e48bcf179a00f441a4033870202ec019820501c500ce62d8c5900663152071c38101c501261c085ed1b46012405d8c5f01c704242b88d130e2a339205dc107022608f4629404997ae0124051c23d02162e9a024cba917922f145e68bc30a2a36c2022c4030776104c07e8d7b055a066400a80ff0976133c151847507660eb40ed8dbb04c210fc299841708da045c051875f0d161a34166855f036a187407180ba802b03fc25d840300220b4c00a82a301f20b2c1d94015880603fc20983bb1af60b4c02280b3055a066400a80110976133c2d785a3030a0e14024804b009a0e6c5b788930eca157c36e82e905a2042c44f8bba870b0ffc3bb4045802205fc7808045030a300a169c5b710450b462f88ba885470de43eb80f8816702cc14481af9c8a03f423682a281770e1422f40b381fe0eec05d879b035e06dc84484bb08060f0c2738d7b1e3e127416880b305a50f0e20982ac81770eec0d780bb076b03fc71e40f984e61fcc13840f1876a0b9c07c40bb8806) (ReplayFast.packedGroup 6 0x1f5c16f41cf87960f3c22584e9024e046c05141c187ee1ed40bf8041014a0fdc00a81c1067601341a482d683831204123417f848e00540be84b91e360fdc1a48471054a12020bece5b048d0106020860b1c46091a020c04101d341c41234041838205f402083f7002a16c40bf812d09de035c22580e883830fdc00a81c10b621ed40e741c187ee005411781c103b6083c31185790bb21d2c0fe85c8838308bc00a82770c1e15e406f8351038109de1fb8276845f0fdc296822f04ef163c3118ffd1fc908be296860f155507f60ed867f097a1db434e41c1838217220e7ceff048d070626785b5097a11e20bec3f702fa053e08c812d09de053c276417d87ee1ed400a8eff1fe9033e55b8d4a80a7033c2d183a900f6014c250849509361244118884e819f01ec0f1807b019e09c41cf87910c41033e1cf807b03fa188203dc053019e0134047807a819f033c0298015080a101c24a849b092208bc06c8199039e1dfa067c0530752168c10684950936128424882311fc901ee14680ce80a70c0c029807b098e2e04392407b8606014c03d82e880a70c0c03d805315560a342498499074a00547f28ffd04ee08640e08303073a014c03d82c315563f947fe860f051a00540e7840302fa0b4a161c6170585014e181852b073a01ec00a82c7051a014c1b58dff042e157c4278145012e0c621b5c28d07da213a163c3030b6601ec00a8213041a074481b82ad058e07e45be88ca860701ec181820d03c50c0e03d870485d32cf41cb8705074a1c941e1836a85872aac211407b85d20ea41cf828d00f614cc29382c304e101ee1d482e9074e0c0c03d839f051a18942af83190db50ba6174826107521b6c10682e98752013423a83a9009a365436c407b87520e641cf804d074e112425b8451083a105c263850d05d2077c04882230d5e3c8403d8fac85d312dc17484c7882e00d46dd42e987520cf409982e8896f0e641d38b81094511861218c06885f118476a439386ca091a1c6c48d093a1a7a1c4c393048d0dce2a08a5a86ab179c6a443539d66091a194c76d0d350c7e18f832796423d9a18fcc9d195a04dc5fe431d86ea0c1e793824685cb18f473442e1853a113216fc28b0c410b660fa80a2851f167c51e40739c6601ca142ce5d1d9509be1f3803e848f147452740bb817634ba0fcc0ff03a201c20e2cfe7170214c442781e30a2a15fc2618697049e08c20d0c1a115f9064657d8257164d061e55580cc82fb2ff46438c47196e0b945db414d905a3dac73e9012819b0334064c0c92145033669280c984a6140a036cd01048e30ca01dc4c30eaa00ec323869c80771d5439e8e7c805300ec38581c5029a00ec01485af04363f941d183a9025e04cc1b28f83096e064c4138027101900a60e2814d0b4e074c5c0803b098600a4341869d0eda3f9419383a307360ea40be80c9025e04cc6ed824120ae3e0c3ae8353019a0824036805f06c607e2066c24106ca1c6c0fc801d09e2064c4ad4029838a05342dc81d3170200ec01480cd1f0500a618f84e51fca0c9c1d183a90192030c097811d026609040c98191071a061c7ec82090052256416c895680531dac241802906aa15120c3c55506ca256c24181870c9a1dca0c8c01d004e0b7c0c841c583a600ec0c5870a829b074c13880a5007605340e241d3807616cc36c417d81923f74228817c838b417c01d40cd82663f92062c28f060d00ee26185bf0d3e19fc34d86c51036175c3ee85c1014a033406280cb07021a3c194803b04de071415f82e1065107161948271198a31b4682851b03a61c3438887370d920bbc217859d057a15bc67b8d0703c2131c68185fb0aa615c41c48538807716fc40d85d70fba170405280cb07021a3c0e2831d198a31b4682803b0a36074c38787110e9e1b2421782850aa60e7c1928cfa863b1a3c19482bf05c314641b98027053d071634783810b7e17042eb832909861a7c24984990d361b1440d87dd014a033406280cb04e200544a48d7b00be3c8437a82e10a0a07142b8831d0b860a3c2ca45058ed60a7c282801d1b1e173c2e1831c85c307241708c86865331cc6688cf9065234ca2ebc81b0fba0c3a2e1cce31aaa0ca463b431d863a341a170cca7192632d40f4879705c114660e78c9318d6321c1948cb4863b33146368cfb1a0a074c28c856f0639154e6808cdb1a8e31d4194c32903a501a61a9845f00d2154a2e0c5bf05561a6a2d7c6ff112916b668d823d1a01160633182b483fb078c0fe86da83571a240d5447382b211ca2bbc2370e9a38c22bac0371ca515c63098b9c8573279c6ea870680e7153403982b901490b9628b85370bea0b92078c52501e1159653c83d914dd156e23c884e87db1f0441843a1970220ba164c5b30b6a012c06b808f1702404c0ed85ad006a15a476c8083081a3fb43f687df06961d520fdccc7047a07ea036c11d025e01b2120ccdb04823402122c6d90f221c12111c2230db108d60e785a084471c140488817055e1c6411a9013002a1fc43eb878f0592156c1d083ed04461edc0e78245165e128a2adc7050f22188438287910436186a161c7910c3d08d6161829b0a0e08d2117c22f1a0a096c60d422f848e08ba190c3e70641152e09f8a648a7b29fc78e8a848477324c643823b193914e60e78c928a1717fc64e44fd89fa35446a785f31a41))) (q (ReplayFast.packedGroup 6 0x2060ed81df005101ee01e83d5031616cc03d85690c860ec41b28379087100f601e8081015a00f480980d300ce109c01680b107b60f941a884d10baa074457e824b105a08c2056c03d202600b4064811b015a2c5c58c847903a20cfa08dc0c9007a109c08d89a507ca26aa08dc03d0192404c21383d5005a019c05883e5162e2c643c684791f663f9478d825881a7109c0e08321003a1b041d68138819300f4040cea1031500f60168f43051a017c016836b007a049c77181ed071900f6146803d00be0dac771849f093a125c1a484d107aa020c0a183730fbe0fac3d58362807b0a3402f836b01de0322016c48d098612f40168081007a0a3402f836b048e3b8c717812701930fac1b9406d8c4a017a01ec247007a020403684c109863c6c01683d5097a123476c805f06e60dac7938ee31c5e1f0408d83ea810301b426084c3007a3c6c01683d52026091c12c81e280db1304261803d1e3600b41ea806d2026091c12c842707aa213c7f880810ad2188a040c84f0f820202036c03d098600b425e848d00da084c29680c9109e0f5426a40c987aa0a342e2805f013f0c1c1b5406d807a14b4261802d097a123402587fd01920f5402f87e7079e0daa01ec02d097a130c246806d007a074404f81331555027e7f28fe71ffa0a3402f836b1dc6091a01ec02d097a130c246803d019901b60c3802d07aa12f4261848d00da027c146805f06d6091c7938ee30b8a20640918fe906c9027e21390131fca3ff4209406d805a12f4261848d007b034c1ea828d00be0dac1238f271dc6158c08e8726805b00b425e809f007a04fc0e8403d807a096c0368cb4813f00f42ab806d805a00f4050806d04263f9c30c813d031501b601e8257005a02840368fe71fca2f047fe8c5102023f8c213406d807a00b405084bd098608344278ff1048e10340fc8426805b00f405084c10986027c128840300da346c78d820f0a5a15fc1018ff11ffa2f5c2e287ef19ce0a346328d4906ca02b4016409f885600f626084c3092200f4809809f04a609340d1812f1fa60814227845b04f70d8c123424d807a027c12984c109860d041268247048216b412cc2110601094e26190130982124409a83bb0262047c0de82531ed60d043858247042a3e6a129c4c30b423fbc2e9409f813e091a126cf6b1a8e41e412c8fef19b509260998700834709347f7824904a6414a04fc03d04f6130c809809f097a13040c3804b1fde035c36d85ad0ac6163409a83730326281c2cd81a31e8e280a13dc4c3202613041468137025e09ec1a083650422148c721824084f7404c0978137026608141b2821105a1081680981371e3601341df82ca807b12f401e820503962ff2102c09f097a113201ec2f10986309c61981e3109e3f9c34c803d1fe230f461a860d0a2630ec1098205173e304402c900b200a406a04fc4c3013e109c809827b184e130c04f901304fa0e84619427d8986027c809820d0e09027e04f827d063d0926124905284fb130c146818704fa3fbc34c86da84fb0a340c3869b01930b24123409f863e027c14c8bf4813f129418f827d013e03240ac842f06463b64123427d897a0f22064c4bd0982027c0ac80c9098225f2064c01d15ae009c772859a813f12f426082e9087a027c00e802715ad027e21e84c109860ba453680c9097a12944e889a909be1dec3ab827d0f160a341b9869b064e213c2c6809f062a0e4423b89d6887b12f40e6431f80be09f613e831e85d3032417482f184f20c7a174c4c109863f9c78d87228193130c34c832704f2032417482f082df135c55e816f08d2060c37384270bba0dca08dc11b04e50fc61f88246862330245f0900d17fd08fe0c3823f03c507ee2e38704818b031418881fa87730ee430e4423993a32b43008cb0880f255400e89f6880b007447643f7995232ac2f98c9687db32b42858cb487d7017c0c983ea846b066411a415f82be017a1e9cb0d04ae1c0a1e5c8f105d624f21e1c145086a213a1d3c97b003a294a1d0c6190315038e071801d0b290e66228841b0ace0da21b6c5c7077a1d541d0436786ce091a1b5c6bd0ac90d46569801d13990cee7b58028863335ec1234303830e0ba67f786da85bf123c2bd875510650b5e26184210d410b4e3da8f1a858f028c294822e814f051c05384268587028c6d280de828305044628426856f0164152c53b1ef50a662068246832f120c0cb428b8b96122213bc0df1606147a117c0a32136037a111c471048d07f6525858d0ea618d46cf83170caa1d043e787a50b9a18141ea8f2f048d073e1ea830683830db456388df07d22b220bfca03003a257a017c2b70a2600ba0a7ca4b0ea614a472b843d1b4d04e64e5801d1591041647a801d126d02065a98081020a044462f4081937a319203ec9cf003a2b52033c58714a101061fb804102fe019c03e842701020a2c0a780a281eb0d24123408187ee01f4213804102fe019c040801510421f5c05187f5027203d2040c271025e029203ed0d3048e11c41a480ff00ce05fc02083f7002a15a404083611dfe14bc111828900f903f615d80fc80cf091c03390d302fe01041fb8015069211c4240881507a6013405140678382077c1fb81cf00ce07f412385d5069211c47068e7b20ca157476082990465073e0e781fd891a425412341cf80820fdc0e0817f039e) (q (ReplayFast.packedGroup 6 0x1bc1918811068609ea027c7c902ce1efc02781c500a90ab607a819107a10a6612d8392851b096c02f419781ce065a143c28900bd0a060ae81d284ef036427441838b3e09dc13e818301960bdc234817300be019c7e384a907c60a1426c827900de07bc1404183853a11a402f8173050e060c71d877d1f8e3b2c26e83d507ba0a32143c29d08d20bdc02f8287050a0c5c1ea83dd07c61d0c71484dd051b12941d3806703c63afa143c05f053a01bc23482f704fa09e40f780a303c6019c7e3828186e61de43be872f0ee2162c76b905a84fb00840f84277803a017c1f4827f050a0bdc4b9427583aa204c13d426780de0d9a130c0f5079903fe07f841081ef03fc07b41cb81fe072a0e8c0ff03a1072607f81c88297052c2134147828e109a0a4c149084d064e0c9842683230644213407f80fe109a12dc299084d024e04984268197032c213411f823e109a094c129084d04d609a8426827f04fc21341338266109a09bc137084d049e093842684b3103c2134125824a109a09dc13b084d04be0978426826304c421341c7838e109a129c287084d01e603c84268233046421340eb81d6109a076c0ed084d03be077842681cf039c21340c18182109a063c0c7084d04b60968426824304842134251851a109a127c4b30de108fe010823e81a70fac069424d83be15da040c0810b2d07ee01081fa8173122c05c424b80420f2a124c5810525091e0ef8308848300842314099840a026206ec02701b901ee026807a84770084405423980421e4a11ac0210dc508c60ed869a845b008415642138042171a104c0210f99081601089ea83e700843f241ed804216a20f1c0210b7d076e01085b483ab0da412341d386c2091a0e2c333048d07061f98246837b0d6c12341a386ba091a0d0c32f048d064e200824683230fd4123407f80fe091a0c5c357048d061e2b48246830b15841234177865a091a0b8c35f048d05b61ac824682d711bc123415f869a091a0aec34b048d053654f801d1319051620288fc828720e400e87fe827b1bec41d4139907a0074401412380820a0208ed01f1c81046e010846320f9037600e89e9107a20e451482bb121a0dcc26b8e0f0efa38ec3b887790e5e13ec0bb84ad030217740ae842701ba18fa071c2470dca109a06cc2470816109a06bc409048d03561b980c91ace1e1c34340c9803a3c4429a40c582e600743a986351d2214d2061c1ef014502a61fe8246813700844c8816d1f621cd41168328810730a45e98c60802f008400b405b8c3e017a025c61f02bd011e054803b828a109a01ac0e300bd00b6269865f08bd00a6023896d10be011c01085bb0b6a1fa48268fed08de0d74041802909d2034c65640298f6a0742010c021005200b434f8683006a1fdc36d4035818a00a65c080d51ed6012c04d803b004200b4014869f04e20244210402980760084016805b0052026c01a802d20260e8c1cd827509da111c1c24029813600ec01a80290676404a014c0290d0600ec01a8021005a0cf41388b350186162411a84a2818700ec0108271166a0cf4014802d0d0608c2014c03b0042033404d803b006a37140149012813700ec010802d04ee028a01dc0350076098401d809b006a109c010802d01923fc434f80c30841032601d809b006a109c010802d038a043434e8097084100ee010884f03b600d401081f30db6404c1d183a90b4e00ec28082470ace0d9204dc021005a026c064869f0d021a0c11c86da8193026c062c021005a0754139409b8b6600d4809809a8187025c086409b9702035201ac035042a0084555809a806b026c01a80c3026a04b406282cf07520d04026852b0fda211c22b834b0ff611bc01682df1001031601a80c3025a04d41c940c38042030c01682770135030e1238083048e026c010884f018610042068ff08187026c01083c2813700840f1809b00421b6a04dc02d0136030c212409b80420c0a01ac021006a174c01a80c9013600847f785a08137026c01080350192033406182a905ad026e01a80210ba500d601a80938106091a025c21300421c2a01ac2470192008401a83a90682013429587fb01ae024c0478b63081a0db201ac0c90136012c01080350d0219fc38581db0acd00d60258523019200b406c81db006a158401d404b805a032401081dd06ca3e6c08f83a3081a0ef47b5804b006a08ea025c021094219f43418755037a14b40624035806a012a06cc021047503260108255004200b40649037094e11e206ac021005a093c2ad40c980422bfa056c39d1561026e048818480f70e7c6e04021841a01ec1468021005a026c41680c90d3e186405640c980f60a340a6409b83a6404c230407b8316026c03d80210192092416240c9813601ec2a5409b841a026a025c04b1702200204dc07b00423f9406a824080f701ec016882d1ed61a7a03dc20d005a20b403d87d7030a026c270857f1ffa062c01080ad027e2e04118882f08aa41543488fdb03220dcc0d0819312b102b60c2809b105a1f5c016870307a6095c587847880f700b40ea403d8d7e2b0a010c247007a00841068028804300f403d8083170202041ea802d0fae05ac1978021088e1154229845104ce0e641db82090afe0e1c0b84021807a00b43eb807b051a017c5c08081004211e406c83ef213e415c0998d9d06e6064c0bf83dd0c5d) (ReplayFast.packedGroup 6 0x27c2f04147a1da0fe2099c5e1013e0a3a091c1cd0001046606b805e822b1a1402f4015802a40ca089c0152061044600a84328213005408440bf802a02fa083c015020d043e00a8330816b005405a410b802a069a07dc015056903c600a829e81d7005417940e7802a3732001c0150005039600a897081bb00544c740d5802a261a069c01512f9032600a8952818b0b140628304816307840ef8991051e02c4062c2bf057a33da058c1e103be2644182828e803f005400f40af83a20002027c29507f1009e00a8974803f09fc4ba401d830a03c200ac01f004e013c00a81c90162010400e80af01ae017c4f490a1074d02f67548758815f009c02780150392010411180af003a32b405e83db0312280a020c04107e20a0c02f40bd86e6009c2e584e9088a12f46c485e08163013c00a81c9004e00741a98a50809f009c06c87b5009d02ae1ec836f07161e9c3ab83430f42222c0ea404f888a0dcc00a801d13d22434055804f05ca1782055c445003a243400a89e914be3d7c514407f818e0b62027c015003a19f46f289e9004e12f410481150ea618d473440238082017a00ac027002a071c05e819b002a02f401180b1004e071c02780c70156017c09e876b00fe415414789690d6901fe00e8a510162031c050807f0962009c0e385cb01b603bc08c83a707b20dbc111816704ea12f41a1879d0bc102ae03f8027038e03741b985e1003a0b3a027c015009e02f401381c7016203140a382730146052c0fa83830155031600a80b104a5008e0588027038e0064008802301ce03040cb844f09d212f442a85e10456034a05ec01501b2009a027c027002a036400a8027038e01fc02789690bc101fe01381c70b961112027c373002a02c401381c7009e06fc0e180eb01ce04f435780c704a601fc0a5404f8b1a007417a872914be0c2c069401582160074528801501f603140138223021617b426783e701aa17842c882e3051e066422284b9009e233c072816501921274013801d027a297c05e83a707e203d43ba83cc8193009c25c84170332164405783e7099e00742518a5f017a0e9c1f8837d0191039601384b9082e178405784b5099e2dbc39683230c6a0e3c61c875b20321f2c64f8d5c81ab0314013801d01aa056407240d5802a0f9c01380d506464334062844481ab02bc77e87b30dd6009c00e890d01aa28a207dc0c5004e042c22280fb146e178207dc0d3066a009a064d019185d031608580670962107c00a801d07ce02bc00f8465145205cc0628a5f0bc6196c242848706e6032437486eb0d9638643ab87bd0d4e03ec1c840c5883e009c06283731cc61782085c319004d0056013805f002a010400e83730216043c396904f02b20c8c4868a5114520e9c1ed818e821f009c00a810f031a18d401384b908da0054020801d121a294451483a702e60f6c057836f0cb23aa46c3875906ed043e327823082170dcc00e8445121a28a40b98e8f1cb218d411885e081cb265c52a40dd84b225a2069c2e3051d009e00f83f9004e00744f48e8901ba0a4a058c0210cf5029e5ed85fb17b1027e16e82d0810305740ea407180421784099819d0632410c173844c80db0aec414405389fa00f630e805e8003000401e8186800300f402f800100da014c0538c9c80a7014c1c98381041e07cc0d78f6b1fc101b602f85b705121892000c03d195a01c464e8081047a32b464e808100be01b40538623196209941368c93190e00040498c8b1e3a0b22040c113021604445db85d1188d01c601e805f04a20a24010819d0bc22ff417382eb0162269201eccad00e200844b4803d084632c42fd8cb503c6094c1f483e70d8100f60388021195a02042c6803d196e17e404f8c9c807b01c404081e3195a25a41b585ed06e6034c2c68f570042150c04f803d012603bc0a4409f9012094c10e810f176d02060388f5700422d0c5a08cad0fd60fb41c68f730a86094c040803d87d20f841f3803d02461b02038ccad0bc20b5c0388cb507da164c10840718bc203940bb82cb0bda01c47fc8a150afa027a038c0e502ee0e0410d8c9d014e074c643803f194e0ea40b8807083a73274053821704da01c20bbc2d716862d042f68cad084632c42fd85f5196a32dc17e81d3070207cc0bb82350423094c1f483f883e7329c1c9820f190e1c2401f41d38bda3fe410982690a56094c643826f194d03961b982d70bda32b40728423196217ec2fa8559196a32dc0f9836b098a3fe407a816b0a56074a0f9ccb107020eac1d28bfd194e0e4c01c8325041e1d3c7f08c870e1e15d2072c48d195a039465b87eb0bf2327404f838107560e9465382111fc20be204fc2d7013e32b2072c5e105960b5c2f68cad03e63fe465a83ed0b2603941f4825283e70e0425f82df03e60eac1d28ca7007e321c108821700e301c40a542df8bc20b5c6568cb507da164c349821d04a632e45db83e91b52043c1768085016e2ff2165c5230a4a0b2a16bc22309dd0b46171897484ab09c41d480de847b024c0a5406d884601b2053c255014e08f464940a79ed610d4053425584aa174c04887ad05a2012c0c3c18700bd0b461fb8547193617fc65942cf9cc62432166c09120310b2e65a869319710b2620c8148858b0b34147427b83a600a40ea427786ea09820b3c22304ed015631e84150cb2359c77488070f62)))) (q (q (ReplayFast.packedGroup 6 0xe54595831907fe00d40288354803700b4019804d018616dc03284bb044601a400f83af093e0dd408e801b050101a60328223005a00cc02680c30b6e01a43b1801b01260202034c033005a01340618397034207bc032822306a612ec2db901f0b7a16ac1ca827701ea03b4090882903aa1d742a1876480cb00b4019804d018616dc032827701de073411e4065809a00b4019801b01260e4c0f7902504a9014e53f828e80a30fe41ee83a6809b00b4129401b89ea28642a180f90ec6006a019c0cb005b0084015c0330bc1007e2458497075d006e0f780a48007000c81386d68033188c08a4017812600ea007c01301ae017c1f880a9037a062c0d1816d002e003c00c801b003e179c70285e1031a32d200fc16d0026068c0c581bd002e003c00c801b06461ebc2758fb50bc2123c00f86b306e61954013834705ba0a3c40381610b35007e0b681a3031606f40098017001e006400d87af01ae0fc4054802a8037035c06c805f07e202a427181c90036007c015903d01e20c3c029402b806a017c2f0818d1aa9007e5258e9d0265006e2678b450bce13d450c8e9d01f6006c22f802d02ba0cac6c981950536031200dc179036a06cc14d808304ba031200cc00f002603641f880d70152062c0b680190ec601442f3802d0a92381472b81b50391006600b826b0a56003c00980d701b20fc405484cf03460f5400c84e30392163402f801f027a0e9c00d803501aa18145ee8c3b0f3e04041e0401b82361ae40d88dbe8033009c00b825f04d6163400980d701b2017c00f83f1037a068c1ea81ef00320c3401a8605192232bc6428bb517f21e7c28b81010e5604247c583a68033163400b801301ae03641f881a30bc232dc00d803520420b74008c161051d003e00b801301b20fc40d18417009a01942f0801301ae126c20d841701b20fc405481bd034607bc034834509ea370403d8653001e004401580a504c602e407b8ec700320ce415b822680d300d42f38b9080cb1264245869f082e004c06c801707e2068c026c26b015a003c00880f70335005e00980d700be036400f83f1015206f40d1816d03de08840bd804d002e114c20b807f1d8e1f3c0c4404d8a56133c117804d0682406404784b9119d005e00981ef034606f406b805f01b2007c1f8868f002e1d4c01a85e7179e347c66689e70a2e1c34075873705de0aec320830f1a19005e00980d902f607b425e83f10152133c0b681ef0d2e1ebc00b81c90352037c0cc894c802f013480c808f06fd004e013801303de068c0de801702f6019403481d1012a09240728d691f3a0bfc22e887701aa38c4052812b0342091a04ac651019101a610381d119122ecc65082b918f901961fc82f50026005c0bd827907aa009c142804480332c4457a81011645005e2c680130346005c1a080ad001e004400c831b00d2043200cc017015a0d0403281c103461344295858d002606f40c5816d03de00640e881f919622edc643801b04be0f1c0dd8c93196e1f8c6524019812a117c00c85790a923f341ef409583a22d0200cc00f08a616340e881f910122edc6438cb704be324c0eb85511915005e00981d10032004c00b81a30b1a006a034c1cb003720245db8101188d00660d180650382004c00b81ef02da0e740e283c5040e04ac06d825f04f2105c268852b0b1a062c1ea801b01e60064361813d0d5e01a425284291fda394414b82ed03a23a946498cb719162edc0eb8c8680d3105c6df84a30d2e199471640198922128400c8775037202c200dc1cb190e20246498cb71916075c5db4019812a006c0ca831a802f0714032839d002606f40d181ef002e088443b901900320df41a74017838a105c03281c109a20e742958013037a068c0b681ef01be0e540868829045e11ec1e38683105e005c110875d0a9e01a2032c1a300260e7407f8619037a07bc04e80a30486025c07b80650441028e00981a3073a03fc30c8877013b07447e0407f84e20d0406f40539a6234d42f78d3280a314ac41f40138322096c0de81a303de094c110801304e23b1c0294013802614bc0c981ef0346096c0c8813f04a606f411080511b82077403f8ff90af21534257407f84a604fc0de825b211a017a028c52f0022013404e80df014605041638ec70566425c2bf90010d2e1a641268199006a2e442514013834607bc0de8253044204fc12d819100a20abc0a8800f0026013403f80df028238cc0708dd10d7600d465b415183de014415781a3037a094c11081dd027e096c02f819102a2050406081a703de01441578253034606f45c0822102da006c20e81550aa1054643b806501be028c3778097052e425a028c1a3037a07bc129822100a2054443b806501be028c3778165015905460d1813f00a205a40f781bd04a62e0411081dd0322096c0b68141018206bc00d81510aa106be028805f034f1abc0ff908d076617920b4c41d02d1062601a8b70827f07bc09a813f04b6064c0c48129032206f40d180a3072a037c1108ec7048200d46a88bdd19c6319c0d38c3a82d3105c0b4417b83de05ec0cb41a7811202d20cdcb1715f204045924197814609c402682cc831f025c03080f6831b16440334189826a04fc051852b045d05de11190a905a505c60e0805e810b0214147416786160a3a046c08d051d05762c185490a1d052e128805e8293) (q (ReplayFast.packedGroup 6 0xdcc235805b00c612f405f906b02121ee43de858d0f4a1d140768025062e17341118035020e0fc402080f5060e05ec0b0837b003903fe25e8373023611ac04a815a8163018c05f8373008a11ac16e85e100ce03c418b873f0ee20dc48354067897a056c17a80b1029d018e0e8806306e60fe404a811c80c70fe41b9806302c6063408e406387f2019c13e8cad001e03fc07a816d06e639d43c1874502320bd4078821b0432018c227836682db02fc64e40ab81ea058204cc0ab06e602fc1fc809901aa35bc02240ab89ae05b405582f705fe03540b1c0af03a203fc0b183c7002105b604a80ab823a0dca001c003032d0006055800081ff000400180fe82d3000c0ce416582fa0002053c0a7000100d601a800082c3000c13d415d800609d2014c00300510536001814c82b707f400041558002000c0d3414b8002000c0cc414980060654000405180a200020a2c003060501ce03980008287132c00041418002000c0c441118002000c0884117822e000209fc00302ca000209ec155000101de03b8000827305040004133800615ca096c1330001047639980008237000c08e4119a1d6000207cc00301f20002079c00301e50386000800301c10456001908081af035c00040c580060314000410d8002000c41240b9800602e400041099d160002082cd850001040660a800081ef3b1400040eb8002000c80740a38002000c05140db9e12000204ec09d000103462fb8000817f09fc00040bb8bfa0002059c593000102a62c88000813f000c6e58000811f000c082408d8bf20002041c3d900010206300800080ff17ec000407b8bea0002036c3e3000101ae1f3800080cf0fa4000405f8c06000202ec605000100be0018a50804b181c00040238c120002010c003004207c4528401b80020f9c02d401398ca06dc05d4001804e004c1fc800101aa02cc25c805e80270dcc009801b0f7638a421d805a8037119c00083710cd219ac28980230c4e0764009805b004a0f94254843b0ef2386413e801b01ca04e417f859920b22bb433b82ef0a6e1e22012c01300b60f94000867901a9008e01180130002016c1f284a900360dc477c85130026016c21d87791c321cbc25483e508ce039409c814305fe1664158805d0d5a19dc33a87988047119c0008f3b01a9006e06a80018046000400981d1004a004c00880810035009601785e1004205740f78187050e068a00dc13d02ce020c012801a805f1a3c01182e10001008e01380010026008c03585e10232088c3da82dd005d00060648067004e025400981cb00020fe40d68171074d019e01183a70026008c81080bf0006004c08c8c6507b6019a035c15d149501560358e46805f000c029810101ee0ed40c7845904e9004e1468001004e000c033805506e601ec036846709520f5c7e487790efa1cbc3b88e3b00aa135c0e68013008a0354072808d0cb205cc0c088a51ace3b84148802e80f701b402a837308ce016c7e480450dfa0392036c3a700aa135c0e68373051a004c03f80ef01ea064c15680eb079a173403d848d093a036c06a806d0bc21db40b6406d81a243b202dc00300cd01561b983f90026056c2f081a9038e016c08480450352034c266822300aa039202dc15b0bc2008c0a2817f0992101c08483730b36088c02a403d800608fc42740138306061c0a581ef002604b40b48148802707bc0098507029600f407e4013829607740098026807f01b401d40138026052c01f810d03de09c201fc14b09fe00fc07e82dd055205842f0403f82ba0a72009c14b027e004c09d803f0b0a143c04f85e102ba046a01fc0130276052c02d803d82ba0522009c14b007e004c0a5803c802708947b5803b0352004c0d5403f8296023c08a80c1051a00ea001c03f00060c64057403f815200fa0d7c15f06cd00fe00181d1005a06bc1c08ca7007e07bc64341af805a003a00dc01b051d058e0b1828e83070aec11640ff8bda03fa0bec5ed0576060a04dc09b051d00d62f6803480bf05f402f41ab8532017a0d4c25900bd069e2f682c683470aec1dc805e83430aec84b419b85760b0a0ccc5ed045d06562f681fa83270e2402f418d85760922039c5ed00e5062e29e828e831317b421f41118bda04420bdc233051d02ce059805e82f315ac147416d851e08ec02f41698472017a0b2c5ed04250586118805e82bb076c02f415b851e081402f41558bda20aa0a8c6a3051d050614785ed02b50096012828e827f017c15d81f6827b142414741338bda34b207dc2bb01f503c615d80f0825729f4147409981320a3a08ec8c1051d046e1fd805e822b0aec804410d8b4a017a084ce9300bd04064b5828e81f317b450a40f79e0e0a3a079ce9d051d03b66bc828e81d73bcc02f40e18bda426206dd049051d035e2f68e1e8197207414740c58bda13e205cc5ed211502b682a828e814b1d7414740a38bda3fc204ec5ed1d8d023e15d85e881071a2414740818bb6017a03fc199051d01ee2ec805e80d30aec11b406585aa0a3a031cd69051d00ce14b828e803f34943498d288037392c0b1806301ed000e0c9804d005a007c0f782550066000c00d81ab002d006e0018033005a0134061801b0b7a16ac1ca83fe800700b40f7801b063a00cc02680c30b6e0e0401a8c3b0006338a00fc01b063a00b4019804d018616dc02f85bd0b56) (ReplayFast.packedGroup 6 0x38a425984db00720fe2011c4b9001e139a000c00101be009c00e80050052178401a81350262047c1108023089e05ac1b9863d068e0b74056859a80472e041b381af08b611442a8400181be04fc013801d0182031c0a0858d0bc20c8c007852b0682008c04f816b0af60b740198000806b007403140098bc20dcc085863d209e0744024400581f215e401f810d017204fc00585e10afe15ec2be802906e618ec10f820b006e00d431b856d0aaa0012000c05b074e12cc000400599761acc35b865505ea012c022906b0f621cbc00481e7000a162c0724009999e321c046813519b5001629f87070e1e0cdc27986d1178e00140048074806b00d4025cce317ba33ac02c81ea80870dcc08584db209e0fe201bc191060d00a60148037007f148c10a821b029500de0058029001a354c09f8253000e07bc06f402980521dec01b805b022e0fe201cd04f01a500de01b810d017203840138223003a036404981d50442057c100403780521ecc2aa843706e500a605c8141021a04fc13280a11c161d5c2c685e1007e00a406380c100b612cc127808300861a541ea83230cde00cc1c980f9076615f40e783a6806701e4357803302f1003631a800d0aaa17841b984370f661d5c7058037042a0554050803f0072163409f80c504ca0aac150802902d60214216832300b6010e25990ca807f016c03580a9049d00e601b800d042a033401b800d042a0554063818504e2024410f81410c6a15542f08373086e1eec71487b31c160aac15081470a4a18d406c8223007219240ae802908b6057c35780a502ad00e60148150806f086c006c03706e6002c154803904a6003429480c501c203ac00c8131001e0884100816b035d003601b800b06e60aa401c8253007e04d4006403f80160dcc01b82a90072094c1388141018e030415082ab00960ecc01f81231ca21abc03c822101fa062c096403f8552002c1b980370072094c01dc04b0126088c110805503a900e631a813f04fa0334038802f145204bc09b865902020e4c1fc85cb022900de00582a902aa052412940298ce60b7401780a9033d00460058252801b32d464e80bb1961002e00e8026800f04fc1328047001603440068517000e00546198c3b001e30b40f487070e2e403460881910139001e0038029027604946234007827e099400580d1001a00a400780110072145c0c8809d00762e4c5d280370226001c152403b8a2e279c018870f0da2017403a805917c500e65d58c6317d2110c05a4011827e002c06880a304be15540088129196d00a6005800d0a2e034409f826504be011c2aa8029007600e443e80370e1e1b4402e806f17a900e609f8265008e15540378c308053011c0148c64801b028c023800d19b500a60908cac801b003409d80a3190d00467198220801b002c068813f04ca028c12f80470aaa003401d806f19b1003600580d1027e09940518555001e06440068011013a00a45d18bbd172e2ee401c884501cd00a62aa887900522f841898c4880531c7c36686cf0e2e1b5407383108023034466a8bbf189e303401c871f218e039a006c13f0146097c094822100e63212005c13f0146097c667813f04ca002c12f8047183e00345cd813b17e5003609f825f001609940238c1f001e3074781805717ca04a45f9400b827e0994051857f04be011c2aa800b001a0e4c5e5852b13ce027c386868f0e6e00fc177400d827e0034043813f04be003c044801118aa04a464a40118112001c2aa800b027e028c2bf825f03223c0c5d48129044202741598069179e004401a400b814604fc132825f00160554347857f0052011c02180870112019c0f4870d0e6e06841774043827e003628b81128017145c09f8015008e04fc12f857f0052019c28b800b18ae04ec620400b806e04fc13280a304be077c09280971a320b040898707000e002c3798061001a31bc02186af02a6342c313819b0451019e687812518a9011e0408067008e04fc12f857f00ee00a46884077808e04fc13280a304be020403d83d50aaa006c01d806f184633345e780b5000e1442037c0a3027e097c78e8220808f020403f8d250036094c03f807b008e01bc05b8071196501be00d807f00f6019c02383d500de1f0409387d7054634e4145830700a101be023807b00fe155403782a3186e083c10180a7062633a2037c04700fe019c1ea85550fae01bc615825719a6083c1c9406f87aa09140bb826100a1011e04083d500ee1f043c880470036024a033c01b07aa1554191806381260e4a014c0290a56027a02ec2db0225008e29580d701d60c1a00ec04500c600742aa8373004601bc02d80bf08d6019c111801b04fa017417d80f102321cec03e83430882058473f800f04cd01f603e872b006a1f0a037c22307e202aa02ec06300ba0264072405d844607243d740238bc200942f082dd0bc2018c00e83730446155400d80bf01ca35bc037841709723aa439f87a30232017417a85cd0dee016c04a80d50966008c07980cb025618d4081406f80c600741118555003604cc01180418c7a034a011cd671dd21ec43d9806f0eae382c34a847d08fe20441a1805b06ce0c8c06d401d8036018c05f8045003a17841b9846b004a008c08487a30cb21dc47b7843702b218d431e872d01b90096054805a803b02fc031801b0162011407f837306e2))) (q (q (ReplayFast.packedGroup 4 0x8a001c009000a000400c81ef001e0044001803a80330024002832300021784006827d0166008425983731452092c32c8223100e295439684b9054e033410c80e90222294c1b780bd0715002600280090002006c2f0800d0032016c00085e102d205d2004c005000217840068fcf0012007c129827d1f4a1c1409e80f7005d007e2f08271019a011c00cc00f019d00260f7820d028a00f2002c02700020034002805b0bc20dcc31e80a91aad001600285e105ce0074000800d04a617847e7801f0176050c84e8ce0800b178417381ee8003000409f81ee8003006400080050011006600c8005005217841b9863d1a6e427466e401980020014014813f0bc20034068807b06e618f40048019003a042c4868a29209e05ac218817308e60fe200cc253199e427468840098b9a04fc0078027003a094c00c40018012000405c813f04be00a42f083730c7600cc00d8252806704fc29580eb001e336467f8c310116002c0894009800209e401485e1001a002402d801d00d6041425987a91c52010a004c001027e094a000c005005204fc2f0800d000209940a5852b0012018c00e810b209e02ba004c00d0bc200a4000813f04ca052c2958033003a042c827800903a2329a019c3d50b1a001c02f87a30ee20dcc31e8033011e416c0a640338f52) (ReplayFast.packedGroup 3 0xbd407d80130d6e04e402983c70011005e0228019002e073464e83f902de032200cc0010cfa395c35b85490cba003404d401782ce003602283f9001a039200ac02d04a6030a009c095004d00460098026801b0594013400380060bba004c027003a000c00882610bc213dc1508003004e016c0088261091a0034071804d002e17841c6827d04ca127c24e8065001219b2006c00d0191004600680ef01910036001800d04463f2c2f0400d834a048a004c06d07f10016290801480071a3c000c00106e6000c2aa85e107f2016c255806d114a0392000c02b001a00142f0802506e600042f0800d0082355a002d04f08da)) (q (ReplayFast.packedGroup 2 0x24c5eb4007805a00c40f2870f0da21c7a001c045005a0dcc0f7810f001e001c6438ca703d21c3439b800d0005001e016804503de094c0098371026a005406f800720d61eec714804e800b00b468d8c9d199e003c09481351a22317c0028c268027002c009400987aa00240284013805a094c000867d002e) (ReplayFast.packedGroup 1 0x1c0008003000a3f2a003c00300160362002c2230007002c004802d04a607bc0028003024632b466d8011000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22186 : (runProg 6 (evenMask 217) (s22186,get4 s22186 0) p22186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h36 h64 h78 h84 h87 h90 h92 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u90 (R u84 Z1441 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1450 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1453 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1454 84) 90) 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z5269 u96 96),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2088,Z6933,Z2088,Z2088⟩,Z2859⟩,⟨⟨(R u84 Z183 84),Z4552,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1222 u20 20) u23 23),(R (R (R Z5574 u23 23) u87 87) u124 124),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u45 Z2308 45),(R Z7302 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z354,(R Z4933 u76 76),Z354,Z354⟩,⟨Z1582,Z6042,Z1582,Z1582⟩,⟨(R u113 Z2512 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3464⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1943,(R (R Z6628 u64 64) u128 128),Z1943,Z1943⟩,(R u113 Z2718 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4197 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1038 84),(R (R Z5429 u23 23) u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2175,Z6978,Z2175,Z2175⟩,(R Z2890 u128 128)⟩,⟨⟨Z247,Z4628,Z247,Z247⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R Z5667 u91 91) u96 96),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u109 Z2327 109),(R Z7372 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z384,(R (R Z4991 u76 76) u91 91),Z384,Z384⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6138,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7681 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3546⟩,⟨⟨(R u30 Z688 30),(R (R Z5145 u78 78) u124 124),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1984,(R Z6732 u16 16),Z1984,Z1984⟩,Z2762,Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4385 u23 23) u36 36) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1100 30),(R (R Z5535 u23 23) u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u43 Z2223 43),(R Z7056 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2968 u26 26)⟩,⟨⟨Z276,(R Z4764 u78 78),Z276,Z276⟩,⟨(R u30 Z1471 30),(R (R Z5760 u36 36) u96 96),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2361 109),Z7417,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3323⟩,⟨⟨Z400,(R (R Z5024 u36 36) u76 76),Z400,Z400⟩,⟨Z1782,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1782,Z1782⟩,⟨(R u49 Z2591 49),Z7834,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3617⟩,⟨⟨Z774,(R (R Z5163 u36 36) u78 78),Z774,Z774⟩,⟨Z2020,(R (R Z6792 u64 64) u128 128),Z2020,Z2020⟩,Z2781,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4420 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R (R (R Z5551 u23 23) u36 36) u87 87),Z1127,Z1127⟩,⟨(R u43 Z2243 43),(R (R Z7151 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z309,(R Z4861 u96 96),Z309,Z309⟩,⟨(R u30 Z1528 30),(R (R Z5783 u96 96) u124 124),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7485 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3395⟩,⟨⟨Z477,(R Z5067 u78 78),Z477,Z477⟩,⟨Z1884,Z6394,Z1884,Z1884⟩,(R u84 Z2664 84),Z3688⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2059,Z6886,Z2059,Z2059⟩,Z2834,(R Z4012 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4148 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1022 84),(R Z5275 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2092,Z6941,Z2092,Z2092⟩,(R Z2866 u64 64)⟩,⟨⟨(R u1 Z195 1),(R Z4565 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1240 84),(R (R (R Z5578 u23 23) u87 87) u124 124),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u45 Z2312 45),(R Z7312 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z360,(R (R (R (R Z4967 u23 23) u76 76) u87 87) u91 91),Z360,Z360⟩,⟨Z1591,Z6058,Z1591,Z1591⟩,⟨(R u113 Z2516 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3489⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5128 u78 78) u91 91) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1962,Z6676,Z1962,Z1962⟩,(R u113 Z2726 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4373 u23 23) u87 87) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),(R (R (R (R Z5522 u23 23) u87 87) u91 91) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2199,(R (R Z7015 u64 64) u128 128),Z2199,Z2199⟩,(R u49 Z2911 49)⟩,⟨⟨Z257,(R (R (R Z4737 u23 23) u76 76) u87 87),Z257,Z257⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z5712 u96 96),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u45 Z2331 45),(R Z7384 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z388,(R (R Z5000 u76 76) u91 91),Z388,Z388⟩,⟨Z1756,Z6186,Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3557⟩,⟨⟨(R Z747 u16 16),(R (R Z5151 u78 78) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1988,Z6736,Z1988,Z1988⟩,Z2769,Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4396 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1104 30),(R (R (R Z5539 u23 23) u87 87) u124 124),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u107 Z2227 107),Z7068,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u90 Z2982 90)⟩,⟨⟨Z286,(R (R Z4815 u23 23) u87 87),Z286,Z286⟩,⟨Z1509,(R Z5764 u96 96),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7428,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3328⟩,⟨⟨Z404,(R (R Z5044 u76 76) u124 124),Z404,Z404⟩,⟨(R u107 Z1815 107),Z6302,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3632⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R Z5167 u78 78),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z2038,Z6822,Z2038,Z2038⟩,Z2785,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4480 u36 36) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,(R (R (R Z5558 u23 23) u36 36) u87 87),Z1134,Z1134⟩,⟨(R u43 Z2249 43),(R Z7182 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z330,(R Z4866 u96 96),Z330,Z330⟩,⟨(R u30 Z1535 30),(R Z5792 u36 36),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨Z2483,Z7561,Z2483,Z2483⟩,Z3432⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5091 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1888,Z6450,Z1888,Z1888⟩,(R u84 Z2673 84),Z3715⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5225 u23 23) u87 87) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2069,Z6898,Z2069,Z2069⟩,(R Z2838 u87 87),(R (R (R Z4068 u23 23) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4160 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1028 84),(R (R Z5420 u23 23) u87 87),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2099,(R (R Z6958 u64 64) u128 128),Z2099,Z2099⟩,Z2873⟩,⟨⟨(R u65 Z226 65),(R Z4574 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z5583 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u109 Z2317 109),(R Z7329 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u30 Z3165 30)⟩,⟨⟨Z369,(R (R (R Z4971 u23 23) u76 76) u87 87),Z369,Z369⟩,⟨(R (R Z1622 u87 87) u96 96),Z6086,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2523 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩,⟨⟨(R u45 Z631 45),(R (R Z5134 u78 78) u91 91),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1967,(R (R Z6706 u64 64) u128 128),Z1967,Z1967⟩,Z2748,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4377 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1090 u87 87),(R (R (R Z5526 u23 23) u87 87) u91 91),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2205,Z7024,Z2205,Z2205⟩,(R u113 Z2937 113)⟩,⟨⟨Z263,(R Z4750 u76 76),Z263,Z263⟩,⟨(R Z1381 u28 28),(R Z5720 u36 36),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2336 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3255⟩,⟨⟨Z392,(R Z5007 u76 76),Z392,Z392⟩,⟨Z1771,(R Z6238 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩,⟨⟨Z753,(R (R Z5155 u78 78) u96 96),Z753,Z753⟩,⟨Z1992,(R Z6767 u16 16),Z1992,Z1992⟩,Z2773,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4405 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1109 30),(R (R (R Z5543 u23 23) u87 87) u96 96),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u107 Z2232 107),(R (R Z7081 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R Z295 u78 78),(R (R Z4820 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1515 u94 94),(R Z5768 u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7467 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3357⟩,⟨⟨(R u65 Z434 65),(R Z5053 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u107 Z1828 107),Z6328,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z5178 u78 78),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z2047,(R (R Z6828 u64 64) u128 128),Z2047,Z2047⟩,(R Z2813 u23 23),Z3882⟩⟩,⟨⟨⟨Z146,(R Z4509 u91 91),Z146,Z146⟩,⟨(R Z1143 u94 94),(R (R Z5562 u23 23) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z2273 107),(R (R Z7237 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z341,(R (R (R Z4911 u76 76) u78 78) u96 96),Z341,Z341⟩,⟨(R u30 (R Z1544 u26 26) 30),(R Z5966 u16 16),(R u30 (R Z1544 u26 26) 30),(R u30 (R Z1544 u26 26) 30)⟩,⟨(R u49 Z2491 49),Z7574,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3437⟩,⟨⟨(R u43 Z521 43),(R (R (R (R Z5103 u23 23) u78 78) u87 87) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u45 Z1898 45),Z6482,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u49 Z2688 49),Z3733⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R (R Z5232 u23 23) u87 87) u124 124),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z2080,(R Z6918 u16 16),Z2080,Z2080⟩,Z2843,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4176 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R Z5425 u23 23) u87 87),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6969,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2882⟩,⟨⟨(R u65 Z233 65),(R Z4585 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1287 90),(R (R Z5653 u91 91) u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 Z2323 109),(R Z7339 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3201⟩,⟨⟨Z380,(R (R (R Z4975 u23 23) u76 76) u87 87),Z380,Z380⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6100 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),Z7676,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩,⟨⟨(R u109 Z660 109),(R Z5140 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1976,Z6718,Z1976,Z1976⟩,Z2757,Z3817⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4381 u23 23) u87 87) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,(R (R (R Z5530 u23 23) u87 87) u91 91),Z1095,Z1095⟩,⟨(R u43 Z2214 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2949⟩,⟨⟨Z270,(R Z4760 u78 78),Z270,Z270⟩,⟨(R Z1385 u28 28),(R (R Z5755 u36 36) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2356 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z396,(R (R Z5016 u76 76) u96 96),Z396,Z396⟩,⟨Z1778,(R Z6274 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2578 49),Z7827,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3613⟩,⟨⟨Z764,(R (R Z5159 u36 36) u78 78),Z764,Z764⟩,⟨Z2008,Z6779,Z2008,Z2008⟩,Z2777,Z3862⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4413 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1113 30),(R (R (R Z5547 u23 23) u87 87) u96 96),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u107 Z2238 107),Z7113,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z299 u78 78),(R (R Z4825 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1521 30),(R Z5775 u96 96),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2456 u64 64),Z7476,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3376⟩,⟨⟨Z459,(R (R Z5063 u78 78) u96 96),Z459,Z459⟩,⟨Z1874,Z6342,Z1874,Z1874⟩,⟨Z2639,(R (R Z7852 u64 64) u128 128),Z2639,Z2639⟩,Z3674⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5183 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2052,Z6875,Z2052,Z2052⟩,Z2819,(R (R Z3994 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4532,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1201,(R (R Z5567 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u45 Z2300 45),(R Z7294 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4923 u23 23) u76 76) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1575,(R (R Z6026 u64 64) u128 128),Z1575,Z1575⟩,⟨(R u113 Z2508 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3458⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u109 Z1925 109),Z6602,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2708 113),Z3758⟩,⟨⟨Z936,(R Z5258 u96 96),Z936,Z936⟩,⟨Z2084,(R Z6929 u16 16),Z2084,Z2084⟩,Z2850,(R Z4116 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1016 84),(R Z5270 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2089,Z6934,Z2089,Z2089⟩,(R Z2861 u64 64)⟩,⟨⟨(R u84 Z186 84),(R (R Z4556 u36 36) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R Z5575 u23 23) u87 87),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R u45 Z2309 45),(R Z7303 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z356,(R Z4935 u76 76),Z356,Z356⟩,⟨Z1584,Z6044,Z1584,Z1584⟩,⟨(R u113 Z2513 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3465⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1950,(R (R Z6650 u64 64) u128 128),Z1950,Z1950⟩,(R u113 Z2719 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4199 u23 23) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z5430 u23 23) u87 87),Z1042,Z1042⟩,⟨Z2176,Z6979,Z2176,Z2176⟩,(R Z2891 u128 128)⟩,⟨⟨Z249,Z4648,Z249,Z249⟩,⟨(R u90 Z1341 90),(R (R (R Z5669 u91 91) u96 96) u124 124),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2328 109),(R Z7374 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z385,(R (R (R Z4992 u76 76) u91 91) u96 96),Z385,Z385⟩,⟨Z1731,Z6154,Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z7682,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3547⟩,⟨⟨(R Z693 u16 16),(R Z5146 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1985,Z6733,Z1985,Z1985⟩,Z2763,Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4387 u23 23) u36 36) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R (R Z5536 u23 23) u87 87),Z1101,Z1101⟩,⟨(R u43 Z2224 43),(R Z7060 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2971 u26 26)⟩,⟨⟨Z277,(R (R Z4770 u23 23) u87 87),Z277,Z277⟩,⟨Z1503,(R Z5761 u96 96),Z1503,Z1503⟩,⟨(R u109 Z2363 109),Z7419,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3324⟩,⟨⟨Z401,(R (R Z5025 u36 36) u76 76),Z401,Z401⟩,⟨Z1784,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩,⟨⟨Z775,(R (R Z5164 u36 36) u78 78),Z775,Z775⟩,⟨Z2021,Z6794,Z2021,Z2021⟩,Z2782,Z3870⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4470 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,(R (R (R Z5553 u23 23) u36 36) u87 87),Z1128,Z1128⟩,⟨(R u43 Z2245 43),Z7155,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3054⟩,⟨⟨(R Z321 u23 23),(R Z4863 u96 96),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u30 Z1529 30),(R Z5785 u96 96),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨Z2476,(R (R Z7487 u64 64) u128 128),Z2476,Z2476⟩,Z3397⟩,⟨⟨(R Z484 u26 26),(R Z5068 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1885,(R (R Z6398 u64 64) u128 128),Z1885,Z1885⟩,Z2666,Z3707⟩,⟨⟨Z883,(R (R Z5208 u23 23) u87 87),Z883,Z883⟩,⟨Z2063,Z6887,Z2063,Z2063⟩,(R Z2835 u87 87),(R (R Z4052 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4152 u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R Z5276 u96 96),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z2093,Z6942,Z2093,Z2093⟩,Z2867⟩,⟨⟨(R u1 Z200 1),(R Z4567 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1243,(R (R Z5579 u23 23) u87 87),Z1243,Z1243⟩,⟨(R u109 Z2314 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z363,(R (R (R Z4968 u23 23) u76 76) u87 87),Z363,Z363⟩,⟨Z1614,Z6074,Z1614,Z1614⟩,⟨(R u113 Z2517 113),Z7637,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3491⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5129 u36 36) u78 78) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1964,Z6682,Z1964,Z1964⟩,Z2731,Z3774⟩⟩,⟨⟨⟨Z35,(R (R (R Z4374 u23 23) u87 87) u91 91),Z35,Z35⟩,⟨Z1076,(R (R (R (R Z5523 u23 23) u36 36) u87 87) u91 91),Z1076,Z1076⟩,⟨Z2202,Z7018,Z2202,Z2202⟩,(R u113 Z2924 113)⟩,⟨⟨Z258,(R Z4743 u76 76),Z258,Z258⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5713 u96 96),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u45 Z2332 45),(R Z7385 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z389,(R (R Z5001 u76 76) u91 91),Z389,Z389⟩,⟨Z1768,(R (R Z6230 u64 64) u128 128),Z1768,Z1768⟩,⟨(R u113 Z2554 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3559⟩,⟨⟨(R Z748 u16 16),(R (R Z5152 u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1989,Z6745,Z1989,Z1989⟩,Z2770,Z3842⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4400 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5540 u23 23) u87 87),Z1105,Z1105⟩,⟨(R u107 Z2228 107),Z7070,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2989⟩,⟨⟨Z289,(R (R (R Z4816 u23 23) u87 87) u96 96),Z289,Z289⟩,⟨Z1510,(R (R Z5765 u96 96) u124 124),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7430,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3339⟩,⟨⟨Z405,(R Z5047 u76 76),Z405,Z405⟩,⟨(R u107 Z1818 107),Z6304,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3633⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z5168 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z2043,Z6823,Z2043,Z2043⟩,Z2786,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4484 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,(R (R Z5559 u23 23) u87 87),Z1137,Z1137⟩,⟨(R u43 Z2252 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z331,(R Z4867 u96 96),Z331,Z331⟩,⟨(R u30 Z1539 30),(R Z5802 u36 36),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R Z2484 u128 128),(R (R Z7565 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3433⟩,⟨⟨Z512,(R (R Z5093 u36 36) u78 78),Z512,Z512⟩,⟨Z1889,Z6466,Z1889,Z1889⟩,(R Z2675 u124 124),Z3716⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z5229 u23 23) u87 87),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z2077,(R (R Z6900 u64 64) u128 128),Z2077,Z2077⟩,(R Z2839 u87 87),(R (R Z4076 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4166 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R (R Z5421 u23 23) u87 87) u96 96),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z2101,Z6959,Z2101,Z2101⟩,Z2876⟩,⟨⟨(R u65 Z227 65),(R Z4576 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1275 u26 26),(R (R (R Z5584 u23 23) u87 87) u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 Z2320 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u30 Z3176 30)⟩,⟨⟨Z372,(R (R (R Z4972 u23 23) u76 76) u87 87),Z372,Z372⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),Z6090,(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨(R u49 Z2524 49),Z7673,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨(R u45 Z634 45),(R (R Z5137 u78 78) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1968,Z6713,Z1968,Z1968⟩,Z2749,Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4378 u23 23) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1091 u87 87),(R (R (R Z5527 u23 23) u87 87) u91 91),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2206,(R (R Z7026 u64 64) u128 128),Z2206,Z2206⟩,Z2942⟩,⟨⟨Z267,(R (R (R Z4754 u23 23) u78 78) u87 87),Z267,Z267⟩,⟨(R Z1382 u28 28),(R Z5724 u36 36),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2337 45),(R Z7392 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z393,(R Z5008 u76 76),Z393,Z393⟩,⟨Z1772,(R Z6246 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3578⟩,⟨⟨Z755,(R (R Z5156 u78 78) u96 96),Z755,Z755⟩,⟨Z1993,(R Z6771 u16 16),Z1993,Z1993⟩,Z2774,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4407 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1110 30),(R (R (R Z5544 u23 23) u87 87) u96 96),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u107 Z2233 107),Z7101,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2993 u124 124)⟩,⟨⟨Z296,(R (R Z4821 u23 23) u87 87),Z296,Z296⟩,⟨(R Z1516 u94 94),(R Z5769 u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7470,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3359⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u107 Z1830 107),Z6330,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R (R Z7848 u64 64) u128 128),Z2626,Z2626⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5179 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2048,(R (R Z6862 u64 64) u128 128),Z2048,Z2048⟩,Z2815,Z3883⟩⟩,⟨⟨⟨Z152,(R Z4512 u91 91),Z152,Z152⟩,⟨(R Z1145 u94 94),(R (R Z5564 u23 23) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z7271 u64 64) u128 128),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u45 Z3115 45)⟩,⟨⟨Z344,(R (R (R Z4912 u36 36) u76 76) u78 78),Z344,Z344⟩,⟨(R u30 (R Z1545 u26 26) 30),Z5982,(R u30 (R Z1545 u26 26) 30),(R u30 (R Z1545 u26 26) 30)⟩,⟨(R u49 Z2505 49),Z7576,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3439⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u45 Z1899 45),Z6486,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u49 Z2692 49),Z3735⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R Z5233 u23 23) u87 87),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z2081,(R Z6920 u16 16),Z2081,Z2081⟩,Z2844,(R Z4105 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4178 u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R Z5426 u23 23) u87 87),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6970 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z237 65),(R Z4586 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u91 91),(R (R Z5654 u36 36) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 Z2324 109),(R Z7340 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z381,(R (R (R (R Z4976 u23 23) u76 76) u87 87) u124 124),Z381,Z381⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6110,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7677 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩,⟨⟨(R u109 Z663 109),(R Z5142 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1979,Z6719,Z1979,Z1979⟩,Z2758,Z3822⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4382 u23 23) u87 87) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1096,(R (R (R Z5531 u23 23) u87 87) u91 91),Z1096,Z1096⟩,⟨(R u43 Z2216 43),(R (R Z7035 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2957⟩,⟨⟨Z271,(R Z4761 u78 78),Z271,Z271⟩,⟨Z1466,(R (R Z5756 u36 36) u96 96),Z1466,Z1466⟩,⟨(R u109 Z2357 109),Z7398,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3263⟩,⟨⟨Z397,(R (R (R Z5018 u76 76) u96 96) u124 124),Z397,Z397⟩,⟨Z1779,(R Z6278 u16 16),Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩,⟨⟨Z767,(R (R Z5160 u36 36) u78 78),Z767,Z767⟩,⟨Z2015,Z6781,Z2015,Z2015⟩,Z2778,Z3863⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4414 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 Z1115 30),(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u107 Z2239 107),Z7115,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z300,(R (R Z4839 u91 91) u96 96),Z300,Z300⟩,⟨(R u30 Z1522 30),(R Z5777 u96 96),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R Z2457 u16 16),(R (R Z7478 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3378⟩,⟨⟨Z460,(R (R Z5064 u36 36) u78 78),Z460,Z460⟩,⟨Z1875,(R (R Z6346 u64 64) u128 128),Z1875,Z1875⟩,(R (R Z2651 u20 20) u36 36),Z3675⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5184 u78 78) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2053,Z6878,Z2053,Z2053⟩,Z2821,(R (R Z3995 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4536,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1215,(R (R Z5570 u23 23) u87 87),Z1215,Z1215⟩,⟨(R u45 Z2301 45),(R Z7295 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3127⟩,⟨⟨(R Z351 u87 87),(R (R Z4925 u76 76) u91 91),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1576,Z6034,Z1576,Z1576⟩,⟨(R u113 Z2509 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3460⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u109 Z1930 109),Z6606,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2712 113),Z3759⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z5259 u36 36),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z2085,(R Z6930 u16 16),Z2085,Z2085⟩,Z2852,(R Z4118 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R Z5271 u96 96),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2090,Z6939,Z2090,Z2090⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z189 u76 76),(R Z4560 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1225 u23 23),(R (R Z5576 u23 23) u87 87),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u45 Z2310 45),(R Z7304 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z357,(R Z4936 u76 76),Z357,Z357⟩,⟨Z1585,Z6054,Z1585,Z1585⟩,⟨(R u113 Z2514 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3467⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z5113 u23 23) u78 78) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1956,(R (R Z6670 u64 64) u128 128),Z1956,Z1956⟩,(R u113 Z2720 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4200 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1063 u23 23),Z5459,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2177,Z6980,Z2177,Z2177⟩,(R Z2892 u128 128)⟩,⟨⟨Z255,Z4692,Z255,Z255⟩,⟨(R u90 Z1342 90),(R (R Z5671 u91 91) u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2329,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2329,Z2329⟩,Z3211⟩,⟨⟨Z386,(R (R (R Z4993 u36 36) u76 76) u91 91),Z386,Z386⟩,⟨(R Z1754 u36 36),(R (R Z6166 u64 64) u128 128),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u113 Z2550 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3553⟩,⟨⟨Z724,(R (R Z5149 u78 78) u96 96),Z724,Z724⟩,⟨Z1986,Z6734,Z1986,Z1986⟩,Z2764,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4388 u23 23) u36 36) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R (R Z5537 u23 23) u87 87),Z1102,Z1102⟩,⟨(R u43 Z2225 43),(R Z7062 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2978⟩,⟨⟨Z283,(R (R Z4799 u23 23) u87 87),Z283,Z283⟩,⟨Z1506,(R Z5762 u96 96),Z1506,Z1506⟩,⟨(R Z2381 u78 78),(R (R Z7422 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3325⟩,⟨⟨Z402,(R Z5032 u76 76),Z402,Z402⟩,⟨(R u43 Z1801 43),Z6294,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),Z7837,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩,⟨⟨Z776,(R Z5165 u78 78),Z776,Z776⟩,⟨Z2026,Z6806,Z2026,Z2026⟩,Z2783,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4472 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,(R (R (R Z5554 u23 23) u36 36) u87 87),Z1131,Z1131⟩,⟨(R u43 Z2246 43),(R (R Z7162 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z323 u23 23),(R Z4864 u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u30 Z1533 30),(R (R Z5787 u96 96) u124 124),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨Z2479,Z7506,Z2479,Z2479⟩,Z3399⟩,⟨⟨(R u90 Z495 90),(R Z5072 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1886,Z6434,Z1886,Z1886⟩,(R u84 Z2667 84),Z3708⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R (R Z5223 u23 23) u87 87) u91 91),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z2064,Z6889,Z2064,Z2064⟩,(R Z2836 u87 87),(R (R (R Z4065 u23 23) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4154 u36 36) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1026 84) 92),Z5298,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z2094,Z6943,Z2094,Z2094⟩,Z2869⟩,⟨⟨(R u65 Z221 65),(R Z4570 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1246 84),(R (R Z5580 u23 23) u87 87),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u109 Z2315 109),(R Z7320 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z365,(R (R (R (R Z4969 u23 23) u76 76) u87 87) u96 96),Z365,Z365⟩,⟨(R (R (R Z1619 u87 87) u91 91) u96 96),Z6078,(R (R (R Z1619 u87 87) u91 91) u96 96),(R (R (R Z1619 u87 87) u91 91) u96 96)⟩,⟨(R u113 Z2518 113),Z7664,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3493⟩,⟨⟨(R u45 Z627 45),(R (R Z5130 u78 78) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1965,(R (R Z6686 u64 64) u128 128),Z1965,Z1965⟩,Z2734,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4375 u23 23) u87 87) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R (R (R Z5524 u23 23) u87 87) u91 91),Z1077,Z1077⟩,⟨Z2203,(R (R Z7021 u64 64) u128 128),Z2203,Z2203⟩,(R u113 Z2928 113)⟩,⟨⟨Z261,(R Z4746 u76 76),Z261,Z261⟩,⟨(R u90 Z1353 90),(R (R Z5714 u96 96) u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2333 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z390,(R (R Z5002 u76 76) u96 96),Z390,Z390⟩,⟨Z1769,(R Z6234 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2555 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3560⟩,⟨⟨(R Z749 u16 16),(R (R Z5153 u78 78) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1990,(R (R Z6747 u64 64) u128 128),Z1990,Z1990⟩,Z2771,Z3843⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4402 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1106 30),(R (R Z5541 u23 23) u87 87),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u107 Z2229 107),Z7076,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z292,(R (R (R Z4817 u23 23) u36 36) u87 87),Z292,Z292⟩,⟨(R Z1513 u94 94),(R Z5766 u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7431,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3351⟩,⟨⟨(R u1 Z414 1),(R (R Z5048 u76 76) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u107 Z1819 107),Z6318,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),Z7843,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3637⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R Z5173 u78 78),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z2044,Z6824,Z2044,Z2044⟩,Z2787,Z3880⟩⟩,⟨⟨⟨Z139,(R Z4500 u91 91),Z139,Z139⟩,⟨Z1140,(R (R Z5560 u23 23) u87 87),Z1140,Z1140⟩,⟨(R u107 Z2269 107),(R (R Z7226 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z333,(R (R Z4904 u76 76) u78 78),Z333,Z333⟩,⟨(R u30 (R Z1540 u26 26) 30),(R Z5854 u124 124),(R u30 (R Z1540 u26 26) 30),(R u30 (R Z1540 u26 26) 30)⟩,⟨(R Z2485 u128 128),Z7570,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3434⟩,⟨⟨(R u43 Z516 43),(R Z5096 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1890,Z6478,Z1890,Z1890⟩,Z2681,Z3719⟩,⟨⟨(R Z908 u26 26),(R (R Z5230 u23 23) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z2078,(R (R Z6916 u64 64) u128 128),Z2078,Z2078⟩,Z2840,(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R (R Z5422 u23 23) u36 36) u87 87),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6965,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2878⟩,⟨⟨(R u65 Z231 65),(R (R Z4578 u96 96) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1279 u26 26),(R (R (R Z5585 u23 23) u87 87) u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 Z2321 109),(R Z7336 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4973 u23 23) u76 76) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1627 30),Z6094,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2525 49),Z7674,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩,⟨⟨(R u109 Z657 109),(R (R Z5138 u78 78) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1969,(R Z6715 u16 16),Z1969,Z1969⟩,Z2754,Z3810⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4379 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1093,(R (R (R Z5528 u23 23) u87 87) u91 91),Z1093,Z1093⟩,⟨(R u43 Z2212 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2946⟩,⟨⟨Z268,(R (R Z4758 u78 78) u96 96),Z268,Z268⟩,⟨(R Z1383 u28 28),Z5749,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2338 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z394,(R (R (R Z5012 u36 36) u76 76) u96 96),Z394,Z394⟩,⟨Z1774,(R Z6248 u16 16),Z1774,Z1774⟩,⟨Z2575,(R (R Z7816 u64 64) u128 128),Z2575,Z2575⟩,Z3601⟩,⟨⟨Z756,(R (R Z5157 u36 36) u78 78),Z756,Z756⟩,⟨Z1994,(R Z6776 u16 16),Z1994,Z1994⟩,Z2775,Z3860⟩⟩,⟨⟨⟨Z87,(R (R Z4408 u23 23) u87 87),Z87,Z87⟩,⟨Z1111,(R (R (R Z5545 u23 23) u87 87) u96 96),Z1111,Z1111⟩,⟨(R u107 Z2234 107),Z7111,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2999⟩,⟨⟨(R Z297 u78 78),(R (R Z4822 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1517 u94 94),(R Z5773 u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7471,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3373⟩,⟨⟨(R u65 Z446 65),(R (R Z5061 u78 78) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1833,Z6334,Z1833,Z1833⟩,⟨Z2628,(R (R Z7850 u64 64) u128 128),Z2628,Z2628⟩,Z3671⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5181 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2049,Z6871,Z2049,Z2049⟩,Z2816,Z3885⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4516 u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1146 u94 94),(R (R Z5565 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z2298 45),(R (R Z7282 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z347 u87 87),(R (R Z4913 u76 76) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1572,Z6014,Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩,⟨⟨(R u43 Z525 43),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u109 Z1918 109),(R (R Z6490 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2693 49),Z3737⟩,⟨⟨(R u90 Z926 90),(R (R Z5234 u23 23) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z2082,(R Z6926 u16 16),Z2082,Z2082⟩,Z2846,(R Z4107 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4184 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1034 84),(R (R Z5427 u23 23) u87 87),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6975,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z239 65),(R Z4592 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R (R Z5663 u36 36) u91 91) u96 96),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u109 Z2325 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z382,(R (R (R Z4977 u23 23) u76 76) u87 87),Z382,Z382⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6114,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),Z7678,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3517⟩,⟨⟨(R u109 Z664 109),(R Z5143 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1981,Z6724,Z1981,Z1981⟩,Z2759,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4383 u23 23) u87 87) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1097 30),(R (R (R Z5532 u23 23) u87 87) u96 96),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u43 Z2219 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2958⟩,⟨⟨Z272,(R Z4762 u78 78),Z272,Z272⟩,⟨(R u30 Z1467 30),(R (R Z5757 u36 36) u96 96),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2358 109),Z7411,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3317⟩,⟨⟨Z398,(R (R Z5019 u76 76) u96 96),Z398,Z398⟩,⟨Z1780,(R Z6280 u16 16),Z1780,Z1780⟩,⟨(R u49 Z2587 49),(R (R Z7831 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3615⟩,⟨⟨Z772,(R (R Z5161 u36 36) u78 78),Z772,Z772⟩,⟨Z2017,Z6786,Z2017,Z2017⟩,Z2779,Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4415 u23 23) u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1124,(R (R (R Z5549 u23 23) u87 87) u96 96),Z1124,Z1124⟩,⟨(R u107 Z2240 107),Z7116,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z302,(R Z4848 u91 91),Z302,Z302⟩,⟨(R u30 Z1523 30),(R Z5779 u96 96),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7482 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3382⟩,⟨⟨Z470,(R Z5065 u78 78),Z470,Z470⟩,⟨Z1876,(R (R Z6348 u64 64) u128 128),Z1876,Z1876⟩,Z2660,Z3680⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5185 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2057,(R (R Z6882 u64 64) u128 128),Z2057,Z2057⟩,Z2827,(R (R Z3996 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4540,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1216,(R (R Z5572 u23 23) u87 87),Z1216,Z1216⟩,⟨(R u45 Z2304 45),(R Z7299 u16 16),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z352 u87 87),(R (R Z4927 u76 76) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1578,(R Z6038 u16 16),Z1578,Z1578⟩,⟨(R u113 Z2510 113),Z7619,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3462⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5109 u23 23) u78 78) u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u109 Z1931 109),Z6610,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2713 113),Z3760⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5264,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2086,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2086,Z2086⟩,Z2853,(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4144 u78 78) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z5272 u96 96),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z2091,Z6940,Z2091,Z2091⟩,(R Z2865 u64 64)⟩,⟨⟨Z194,(R Z4562 u96 96),Z194,Z194⟩,⟨(R u84 Z1239 84),(R (R Z5577 u23 23) u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2311 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z359,(R (R (R Z4952 u23 23) u76 76) u87 87),Z359,Z359⟩,⟨Z1588,Z6056,Z1588,Z1588⟩,⟨(R u113 Z2515 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3488⟩,⟨⟨Z618,(R (R (R Z5114 u23 23) u78 78) u87 87),Z618,Z618⟩,⟨Z1959,Z6674,Z1959,Z1959⟩,(R u113 Z2725 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4218 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1064 u23 23),(R (R (R Z5521 u23 23) u87 87) u91 91),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2178,(R (R Z6981 u64 64) u128 128),Z2178,Z2178⟩,(R u49 Z2902 49)⟩,⟨⟨Z256,(R Z4734 u76 76),Z256,Z256⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z5710 u96 96),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u45 Z2330 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z387,(R (R Z4997 u76 76) u91 91),Z387,Z387⟩,⟨(R Z1755 u36 36),Z6174,(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u113 Z2551 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3555⟩,⟨⟨(R Z746 u16 16),(R (R Z5150 u78 78) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1987,Z6735,Z1987,Z1987⟩,Z2768,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4392 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1103 30),(R (R Z5538 u23 23) u87 87),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u107 Z2226 107),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2979 90)⟩,⟨⟨Z285,(R (R (R Z4814 u23 23) u87 87) u91 91),Z285,Z285⟩,⟨Z1507,(R Z5763 u96 96),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7426,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3327⟩,⟨⟨Z403,(R Z5042 u76 76),Z403,Z403⟩,⟨(R Z1807 u36 36),Z6298,(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R u113 Z2604 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩,⟨⟨Z812,(R Z5166 u78 78),Z812,Z812⟩,⟨Z2032,(R (R Z6817 u64 64) u128 128),Z2032,Z2032⟩,Z2784,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4476 u91 91) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,(R (R (R Z5557 u23 23) u36 36) u87 87),Z1133,Z1133⟩,⟨(R u43 Z2248 43),(R (R Z7171 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z328,(R (R Z4865 u96 96) u124 124),Z328,Z328⟩,⟨(R u30 Z1534 30),(R Z5788 u96 96),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R Z2482 u128 128),(R (R Z7556 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3417⟩,⟨⟨(R u90 Z505 90),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1887,(R (R Z6446 u64 64) u128 128),Z1887,Z1887⟩,(R u84 Z2670 84),Z3710⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (R Z5224 u23 23) u87 87),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z2065,Z6895,Z2065,Z2065⟩,(R Z2837 u87 87),(R (R (R Z4067 u23 23) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4156 u36 36) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1027 84),(R (R (R Z5419 u23 23) u87 87) u91 91),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2095,(R (R Z6945 u64 64) u128 128),Z2095,Z2095⟩,Z2870⟩,⟨⟨(R u65 Z225 65),(R Z4572 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R Z5582 u23 23) u87 87),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u109 Z2316 109),(R Z7328 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3158⟩,⟨⟨Z366,(R (R (R (R Z4970 u23 23) u36 36) u76 76) u87 87),Z366,Z366⟩,⟨(R (R (R Z1620 u87 87) u91 91) u96 96),Z6080,(R (R (R Z1620 u87 87) u91 91) u96 96),(R (R (R Z1620 u87 87) u91 91) u96 96)⟩,⟨(R u113 Z2521 113),Z7667,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩,⟨⟨(R u45 Z628 45),(R (R Z5132 u78 78) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1966,(R (R Z6698 u64 64) u128 128),Z1966,Z1966⟩,Z2737,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4376 u23 23) u87 87) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1089 u87 87),(R (R (R Z5525 u23 23) u87 87) u91 91),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2204,Z7023,Z2204,Z2204⟩,(R u113 Z2930 113)⟩,⟨⟨Z262,(R Z4747 u76 76),Z262,Z262⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5715 u96 96),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 Z2335 45),(R Z7389 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3237⟩,⟨⟨Z391,(R (R Z5003 u36 36) u76 76),Z391,Z391⟩,⟨Z1770,(R Z6236 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2556 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3572⟩,⟨⟨Z752,(R (R (R Z5154 u78 78) u96 96) u124 124),Z752,Z752⟩,⟨Z1991,Z6752,Z1991,Z1991⟩,Z2772,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4404 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R (R (R (R Z5542 u23 23) u36 36) u87 87) u96 96),Z1107,Z1107⟩,⟨(R u107 Z2230 107),Z7079,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R Z294 u78 78),(R (R Z4818 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1514 u94 94),(R Z5767 u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7433 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3352⟩,⟨⟨(R u1 Z423 1),(R Z5050 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u107 Z1827 107),Z6326,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5177 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z2046,Z6826,Z2046,Z2046⟩,Z2795,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4508 u91 91),Z141,Z141⟩,⟨(R Z1142 u94 94),(R (R Z5561 u23 23) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z2270 107),Z7232,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3105⟩,⟨⟨Z335,(R (R (R (R Z4907 u23 23) u76 76) u78 78) u87 87),Z335,Z335⟩,⟨(R u30 (R Z1541 u26 26) 30),Z5856,(R u30 (R Z1541 u26 26) 30),(R u30 (R Z1541 u26 26) 30)⟩,⟨(R Z2486 u128 128),Z7572,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3436⟩,⟨⟨(R u43 Z519 43),(R Z5097 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u45 Z1892 45),Z6480,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2682 49),Z3722⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R Z5231 u23 23) u87 87),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z2079,(R Z6917 u16 16),Z2079,Z2079⟩,Z2841,(R (R Z4084 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4170 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1031 84),(R (R Z5423 u23 23) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6967,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2879⟩,⟨⟨(R u65 Z232 65),(R (R Z4580 u96 96) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1286 90),(R (R Z5586 u23 23) u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 Z2322 109),(R Z7337 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3189⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4974 u23 23) u76 76) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6098 u64 64) u128 128),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z7675,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩,⟨⟨(R u109 Z659 109),(R (R Z5139 u36 36) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1975,Z6716,Z1975,Z1975⟩,Z2756,Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4380 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1094 u87 87),(R (R (R (R Z5529 u23 23) u87 87) u91 91) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z2213 43),Z7031,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2947⟩,⟨⟨Z269,(R (R Z4759 u36 36) u78 78),Z269,Z269⟩,⟨(R Z1384 u28 28),(R (R Z5754 u36 36) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2339 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z395,(R (R Z5013 u76 76) u96 96),Z395,Z395⟩,⟨Z1775,(R Z6266 u16 16),Z1775,Z1775⟩,⟨(R u49 Z2576 49),(R (R Z7826 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3602⟩,⟨⟨Z758,(R (R Z5158 u36 36) u78 78),Z758,Z758⟩,⟨Z1995,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1995,Z1995⟩,Z2776,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4412 u23 23) u87 87) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z1112 30),(R (R (R Z5546 u23 23) u87 87) u96 96),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u107 Z2235 107),Z7112,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z298 u78 78),(R (R Z4824 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1518,(R Z5774 u96 96),Z1518,Z1518⟩,⟨Z2435,Z7475,Z2435,Z2435⟩,Z3375⟩,⟨⟨Z455,(R Z5062 u78 78),Z455,Z455⟩,⟨Z1864,Z6336,Z1864,Z1864⟩,⟨Z2633,(R (R Z7851 u64 64) u128 128),Z2633,Z2633⟩,Z3672⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2051,(R (R Z6873 u64 64) u128 128),Z2051,Z2051⟩,Z2818,(R (R Z3993 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4520 u36 36),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1147 u94 94),(R (R Z5566 u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z349 u87 87),(R (R Z4915 u76 76) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1573,Z6022,Z1573,Z1573⟩,⟨(R u113 Z2507 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z5106 u23 23) u36 36) u78 78) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u109 Z1924 109),(R (R Z6530 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2694 49),Z3756⟩,⟨⟨(R u90 Z927 90),(R (R Z5248 u91 91) u96 96),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2083,(R Z6927 u16 16),Z2083,Z2083⟩,Z2847,(R Z4115 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4188 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R (R Z5428 u23 23) u87 87) u124 124),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z2155,Z6976,Z2155,Z2155⟩,Z2889⟩,⟨⟨Z244,(R Z4596 u36 36),Z244,Z244⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z5664 u91 91) u96 96),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u109 Z2326 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z383,(R (R (R Z4978 u23 23) u76 76) u87 87),Z383,Z383⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6122,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z7679,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3519⟩,⟨⟨(R u30 Z677 30),(R Z5144 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1982,(R (R Z6730 u64 64) u128 128),Z1982,Z1982⟩,Z2760,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4384 u23 23) u87 87) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,(R (R (R Z5533 u23 23) u36 36) u87 87),Z1098,Z1098⟩,⟨(R u43 Z2222 43),Z7041,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2960⟩,⟨⟨Z273,(R Z4763 u78 78),Z273,Z273⟩,⟨(R u30 Z1468 30),(R (R Z5759 u36 36) u96 96),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2360 109),Z7415,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3322⟩,⟨⟨Z399,(R (R Z5020 u76 76) u96 96),Z399,Z399⟩,⟨Z1781,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1781,Z1781⟩,⟨(R u49 Z2588 49),Z7833,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3616⟩,⟨⟨Z773,(R (R (R Z5162 u36 36) u78 78) u124 124),Z773,Z773⟩,⟨Z2018,Z6790,Z2018,Z2018⟩,Z2780,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4416 u23 23) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1125,(R (R (R Z5550 u23 23) u87 87) u96 96),Z1125,Z1125⟩,⟨(R u107 Z2241 107),(R (R Z7117 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z305,(R Z4860 u96 96),Z305,Z305⟩,⟨(R u30 Z1527 30),(R Z5781 u96 96),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7483,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3392⟩,⟨⟨Z472,(R Z5066 u78 78),Z472,Z472⟩,⟨Z1879,Z6386,Z1879,Z1879⟩,(R u84 Z2661 84),Z3684⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5187 u78 78) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2058,(R Z6885 u16 16),Z2058,Z2058⟩,Z2830,(R Z4004 u91 91)⟩⟩,⟨⟨⟨Z180,Z4548,Z180,Z180⟩,⟨Z1221,(R (R Z5573 u23 23) u87 87),Z1221,Z1221⟩,⟨(R u45 Z2307 45),(R Z7301 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z353,(R (R Z4928 u36 36) u76 76),Z353,Z353⟩,⟨Z1579,(R Z6040 u16 16),Z1579,Z1579⟩,⟨(R u113 Z2511 113),Z7620,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3463⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1939,(R (R Z6626 u64 64) u128 128),Z1939,Z1939⟩,(R u113 Z2714 113),Z3762⟩,⟨⟨(R u84 Z972 84),Z5267,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2087,Z6932,Z2087,Z2087⟩,Z2856,(R (R (R Z4133 u23 23) u78 78) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22186 ok22186)
