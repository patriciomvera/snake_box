import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25211 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 210263) (lf 5637) (lf 5637)) (node (lf 7661178405) (lf 8950045084254232) (lf 7661178405) (lf 7661178405)) (node (lf 17062723119) (lf 15348108648484) (lf 17062723119) (lf 17062723119)) (node (lf 115423) (lf 6486041118662692) (lf 115423) (lf 115423))) (node (node (lf 27022135943) (lf 13216056901656) (lf 27022135943) (lf 27022135943)) (node (lf 14641550885) (lf 14589766969374) (lf 14641550885) (lf 14641550885)) (node (lf 8036632797480068) (lf 7329775102217224) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 31332864681) (lf 17616121390122) (lf 31332864681) (lf 31332864681))) (node (node (lf 6581132813) (lf 27431598156) (lf 6581132813) (lf 6581132813)) (node (lf 8386960926004366) (lf 14591646017580) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020685853485732934) (lf 14315683858444) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 25303558692912) (lf 8317830188539960) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 7612489329617032) (lf 7190825392963600) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 33201943223) (lf 14183088299080) (lf 33201943223) (lf 33201943223)) (node (lf 60999) (lf 8314800894396430) (lf 60999) (lf 60999)) (lf 200969))) (node (node (node (lf 99979) (lf 209251) (lf 99979) (lf 99979)) (node (lf 14107828777) (lf 14588962711576) (lf 14107828777) (lf 14107828777)) (node (lf 50163359) (lf 34418283562) (lf 50163359) (lf 50163359)) (node (lf 117443) (lf 6697971986495524) (lf 117443) (lf 117443))) (node (node (lf 11279883) (lf 14044987168798) (lf 11279883) (lf 11279883)) (node (lf 25412589221) (lf 12529524829224) (lf 25412589221) (lf 25412589221)) (node (lf 5912387943877871624) (lf 7330599735944200) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62772939) (lf 17616122962992) (lf 62772939) (lf 62772939))) (node (node (lf 23794622089) (lf 51181688) (lf 23794622089) (lf 23794622089)) (node (lf 23802501801) (lf 7895891256059950) (lf 23802501801) (lf 23802501801)) (node (lf 10892384841) (lf 16240641856524) (lf 10892384841) (lf 10892384841)) (node (lf 66973427) (lf 8319479992864828) (lf 66973427) (lf 66973427))) (node (node (lf 29846224534) (lf 15412521648144) (lf 29846224534) (lf 29846224534)) (node (lf 31748663) (lf 17482160601164) (lf 31748663) (lf 31748663)) (node (lf 8670640303869078) (lf 17616919359502) (lf 8670640303869078) (lf 8670640303869078)) (lf 198949))) (node (node (node (lf 43324037) (lf 211321) (lf 43324037) (lf 43324037)) (node (lf 31321313957) (lf 11566111019038) (lf 31321313957) (lf 31321313957)) (node (lf 17070641) (lf 34418303056) (lf 17070641) (lf 17070641)) (node (lf 27576869) (lf 17620146364452) (lf 27576869) (lf 27576869))) (node (node (lf 10615537167) (lf 26217607212) (lf 10615537167) (lf 10615537167)) (node (lf 8468586023) (lf 15415743922216) (lf 8468586023) (lf 8468586023)) (node (lf 7614145052117128) (lf 8316999112361992) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16317982808236) (lf 7331842055243824) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 55913107) (lf 6132957760207888) (lf 55913107) (lf 55913107)) (node (lf 14444051) (lf 7895892329801782) (lf 14444051) (lf 14444051)) (node (lf 28105874121) (lf 13493731356684) (lf 28105874121) (lf 28105874121)) (node (lf 130687) (lf 8389849811308612) (lf 130687) (lf 130687))) (node (node (lf 26147) (lf 10878110940184) (lf 26147) (lf 26147)) (node (lf 25952604825) (lf 17484844955744) (lf 25952604825) (lf 25952604825)) (node (lf 42571) (lf 6274932737073172) (lf 42571) (lf 42571)) (lf 203057))) (node (node (node (lf 52240007) (lf 221567) (lf 52240007) (lf 52240007)) (node (lf 10492233332577826) (lf 7050089782607902) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 101059) (lf 8172550771186696) (lf 101059) (lf 101059)) (node (lf 29150759) (lf 8316178505166886) (lf 29150759) (lf 29150759))) (node (node (lf 23529856651) (lf 14182435036224) (lf 23529856651) (lf 23529856651)) (node (lf 25682075303) (lf 13217256472620) (lf 25682075303) (lf 25682075303)) (node (lf 14651005453) (lf 14312731057164) (lf 14651005453) (lf 14651005453)) (node (lf 17486886587566) (lf 6908805221740594) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 6414433838244998) (lf 11564230922256) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16009749) (lf 14182014557248) (lf 16009749) (lf 16009749)) (node (lf 109267) (lf 34411153420) (lf 109267) (lf 109267)) (lf 34560918209)) (node (node (lf 7394315783) (lf 7189589516114968) (lf 7394315783) (lf 7394315783)) (node (lf 33604330666) (lf 28371355660) (lf 33604330666) (lf 33604330666)) (node (lf 25475669) (lf 6485353923890212) (lf 25475669) (lf 25475669)) (lf 214345)))) (node (node (node (node (lf 4650039322884967428) (lf 212315) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587436553) (lf 13764327936024) (lf 6587436553) (lf 6587436553)) (node (lf 17062194719) (lf 14522670142502) (lf 17062194719) (lf 17062194719)) (node (lf 115297) (lf 8174890991509540) (lf 115297) (lf 115297))) (node (node (lf 27017945737) (lf 21917397016) (lf 27017945737) (lf 27017945737)) (node (lf 8200149541) (lf 8952244912832542) (lf 8200149541) (lf 8200149541)) (node (lf 52792967) (lf 6485625043702792) (lf 52792967) (lf 52792967)) (node (lf 16042568028328) (lf 8316179042037802) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10876100105) (lf 27700033614) (lf 10876100105) (lf 10876100105)) (node (lf 8737021485) (lf 23118016556) (lf 8737021485) (lf 8737021485)) (node (lf 32132931275) (lf 34402748428) (lf 32132931275) (lf 32132931275)) (node (lf 64874163) (lf 8390123078604856) (lf 64874163) (lf 64874163))) (node (node (lf 96404) (lf 7191375148781584) (lf 96404) (lf 96404)) (node (lf 33199842983) (lf 15420038889544) (lf 33199842983) (lf 33199842983)) (node (lf 111315) (lf 6204150870201358) (lf 111315) (lf 111315)) (lf 198925))) (node (node (node (lf 68101) (lf 209257) (lf 68101) (lf 68101)) (node (lf 24874667685) (lf 8952244107526168) (lf 24874667685) (lf 24874667685)) (node (lf 66944671) (lf 34415140912) (lf 66944671) (lf 66944671)) (node (lf 118467) (lf 8316453114640420) (lf 118467) (lf 118467))) (node (node (lf 27156618379) (lf 15415081746462) (lf 27156618379) (lf 27156618379)) (node (lf 31859237549) (lf 7472853348814888) (lf 31859237549) (lf 31859237549)) (node (lf 28104298121) (lf 7331012052807688) (lf 28104298121) (lf 28104298121)) (node (lf 121453) (lf 8175442357940272) (lf 121453) (lf 121453))) (node (node (lf 23660403848) (lf 5921439209238544) (lf 23660403848) (lf 23660403848)) (node (lf 23802499729) (lf 15416549228590) (lf 23802499729) (lf 23802499729)) (node (lf 21274185) (lf 12942899699724) (lf 21274185) (lf 21274185)) (node (lf 17487962426550) (lf 17623910766652) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 17055257) (lf 17474107535376) (lf 17055257) (lf 17055257)) (node (lf 16255315481) (lf 15420844195918) (lf 16255315481) (lf 16255315481)) (node (lf 25473609) (lf 17617724668942) (lf 25473609) (lf 25473609)) (lf 208165))) (node (node (node (lf 51726981) (lf 219513) (lf 51726981) (lf 51726981)) (node (lf 31319216777) (lf 7189452882466846) (lf 31319216777) (lf 31319216777)) (node (lf 34544647869) (lf 12112894105608) (lf 34544647869) (lf 34544647869)) (node (lf 51781) (lf 17623904475172) (lf 51781) (lf 51781))) (node (node (lf 4866635143709728266) (lf 13770113454126) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 8468059687) (lf 7048854711065644) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701662856) (lf 8388192490790920) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33349167) (lf 17618538891312) (lf 33349167) (lf 33349167))) (node (node (lf 14588969297028) (lf 7469963909544976) (lf 14588969297028) (lf 14588969297028)) (node (lf 63792787) (lf 15417622970422) (lf 63792787) (lf 63792787)) (node (lf 28105872017) (lf 34408001548) (lf 28105872017) (lf 28105872017)) (node (lf 13449173378055230) (lf 17624181300292) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 91811) (lf 7189177199251480) (lf 91811) (lf 91811)) (node (lf 13219017609368) (lf 14523467587592) (lf 13219017609368) (lf 13219017609368)) (node (lf 6237280849675981850) (lf 6626913899537428) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 199997))) (node (node (node (lf 70153) (lf 11979104214032) (lf 70153) (lf 70153)) (node (lf 45963947) (lf 7894514719031326) (lf 45963947) (lf 45963947)) (node (lf 11428729413) (lf 6485212726839304) (lf 11428729413) (lf 11428729413)) (node (lf 61197991) (lf 17617462523942) (lf 61197991) (lf 61197991))) (node (node (lf 27824823943) (lf 15419385626688) (lf 27824823943) (lf 27824823943)) (node (lf 32128197295) (lf 7472853885685804) (lf 32128197295) (lf 32128197295)) (node (lf 31864494795) (lf 12114504722444) (lf 31864494795) (lf 31864494795)) (node (lf 29153897) (lf 17617465669682) (lf 29153897) (lf 29153897))) (node (node (lf 14955017) (lf 7048713514014736) (lf 14955017) (lf 14955017)) (node (lf 93751) (lf 15418964099136) (lf 93751) (lf 93751)) (node (lf 109141) (lf 16248963387404) (lf 109141) (lf 109141)) (lf 34560655552)) (node (node (lf 5299825683971458054) (lf 7049401782529048) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 16794286637) (lf 14522663851022) (lf 16794286637) (lf 16794286637)) (node (lf 32815701) (lf 7329778860313636) (lf 32815701) (lf 32815701)) (lf 216397)))) (node (node (node (node (lf 83589) (lf 215393) (lf 83589) (lf 83589)) (node (lf 14103629321) (lf 14039205845016) (lf 14103629321) (lf 14103629321)) (node (lf 50691743) (lf 14525087119402) (lf 50691743) (lf 50691743)) (node (lf 17622443342040) (lf 6626916047021092) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 7047339141565572) (lf 17476664491032) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14645748269) (lf 11842330056744) (lf 14645748269) (lf 14645748269)) (node (lf 102985) (lf 6486037360566280) (lf 102985) (lf 102985)) (node (lf 29153899) (lf 8316591358901290) (lf 29153899) (lf 29153899))) (node (node (lf 6581131785) (lf 28505337940) (lf 6581131785) (lf 6581131785)) (node (lf 17064495) (lf 7894516866514990) (lf 17064495) (lf 17064495)) (node (lf 32132404879) (lf 15965226028044) (lf 32132404879) (lf 32132404879)) (node (lf 32830037) (lf 17617736727612) (lf 32830037) (lf 32830037))) (node (node (lf 57768084) (lf 8950593766330384) (lf 57768084) (lf 57768084)) (node (lf 8668436978558118) (lf 14595940984908) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 111255) (lf 6697144399978510) (lf 111255) (lf 111255)) (lf 208141))) (node (node (node (lf 18092549) (lf 209263) (lf 18092549) (lf 18092549)) (node (lf 23800925833) (lf 6133646834028574) (lf 23800925833) (lf 23800925833)) (node (lf 8950050333482142) (lf 14526164535352) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 120483) (lf 8316590553594916) (lf 120483) (lf 120483))) (node (node (lf 4830535838627795972) (lf 26213939230) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 16243075668650) (lf 7895340694935592) (lf 16243075668650) (lf 16243075668650)) (node (lf 28104297097) (lf 17616917786632) (lf 28104297097) (lf 28104297097)) (node (lf 28613165) (lf 6697973597108272) (lf 28613165) (lf 28613165))) (node (node (lf 27963499144) (lf 7047339124469776) (lf 27963499144) (lf 27963499144)) (node (lf 25950509713) (lf 7894517940256822) (lf 25950509713) (lf 25950509713)) (node (lf 21273161) (lf 15966568210444) (lf 21273161) (lf 21273161)) (node (lf 33356411) (lf 8317830993846334) (lf 33356411) (lf 33356411))) (node (node (lf 25461279) (lf 6414433812757528) (lf 25461279) (lf 25461279)) (node (lf 14963225) (lf 17482429036622) (lf 14963225) (lf 14963225)) (node (lf 23368217) (lf 8390117441460238) (lf 23368217) (lf 23368217)) (lf 207143))) (node (node (node (lf 10228231) (lf 212349) (lf 10228231) (lf 10228231)) (node (lf 8174891678910600) (lf 8948671500015646) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 25953661617) (lf 14311925749768) (lf 25953661617) (lf 25953661617)) (node (lf 61196997) (lf 6486041387098150) (lf 61196997) (lf 61196997))) (node (node (lf 23526186635) (lf 15419380908078) (lf 23526186635) (lf 23526186635)) (node (lf 14910510607) (lf 7893279647489068) (lf 14910510607) (lf 14910510607)) (node (lf 54368971) (lf 8390116636153864) (lf 54368971) (lf 54368971)) (node (lf 34288293583) (lf 17620149510192) (lf 34288293583) (lf 34288293583))) (node (node (lf 40185491) (lf 8947707548285968) (lf 40185491) (lf 40185491)) (node (lf 16016933) (lf 7895069038252096) (lf 16016933) (lf 16016933)) (node (lf 30253882001) (lf 15968178829324) (lf 30253882001) (lf 30253882001)) (node (lf 34560929519) (lf 8390126299830352) (lf 34560929519) (lf 34560929519))) (node (node (lf 23264053893) (lf 11565305712664) (lf 23264053893) (lf 23264053893)) (node (lf 49637035) (lf 14527762571272) (lf 49637035) (lf 49637035)) (node (lf 128733) (lf 6908801195208724) (lf 128733) (lf 128733)) (lf 220481))) (node (node (node (lf 9808654857) (lf 21915299856) (lf 9808654857) (lf 9808654857)) (node (lf 8245123388097674) (lf 13765134290974) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5840189336935760900) (lf 8174062599686152) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60657319) (lf 17623368126502) (lf 60657319) (lf 60657319))) (node (node (lf 7258857692533894) (lf 26222852160) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25681548943) (lf 7473128763594796) (lf 25681548943) (lf 25681548943)) (node (lf 31867642573) (lf 34398545932) (lf 31867642573) (lf 31867642573)) (node (lf 29151793) (lf 17624176581682) (lf 29151793) (lf 29151793))) (node (node (lf 24870465161) (lf 11839109879824) (lf 24870465161) (lf 24870465161)) (node (lf 5588619561984091158) (lf 17480549986368) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 15147331855556) (lf 34422184972) (lf 15147331855556) (lf 15147331855556)) (lf 199939)) (node (node (lf 24606232199) (lf 12527378394136) (lf 24606232199) (lf 24606232199)) (node (lf 99005) (lf 14523470733332) (lf 99005) (lf 99005)) (node (lf 115421) (lf 17614509198372) (lf 115421) (lf 115421)) (lf 216399)))) (node (node (node (node (lf 83591) (lf 197987) (lf 83591) (lf 83591)) (node (lf 7661177353) (lf 14176644799512) (lf 7661177353) (lf 7661177353)) (node (lf 34276212407) (lf 15971283161130) (lf 34276212407) (lf 34276212407)) (node (lf 6381115388755739682) (lf 8175440747327524) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7048439728771716) (lf 12528863702046) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14641547789) (lf 7893279110618152) (lf 14641547789) (lf 14641547789)) (node (lf 14114132489) (lf 7330462296989704) (lf 14114132489) (lf 14114132489)) (node (lf 65919723) (lf 17623369175082) (lf 65919723) (lf 65919723))) (node (node (lf 10884489741) (lf 30115950688) (lf 10884489741) (lf 10884489741)) (node (lf 17064489) (lf 13767281774638) (lf 17064489) (lf 17064489)) (node (lf 8389164252632206) (lf 12667215434764) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 126583) (lf 8177093236006972) (lf 126583) (lf 126583))) (node (node (lf 16530971) (lf 7895474912664592) (lf 16530971) (lf 16530971)) (node (lf 94777) (lf 15420575760460) (lf 94777) (lf 94777)) (node (lf 114375) (lf 17615845613582) (lf 114375) (lf 114375)) (lf 206095))) (node (node (node (lf 9710085) (lf 216433) (lf 9710085) (lf 9710085)) (node (lf 24876765861) (lf 7189178004557854) (lf 24876765861) (lf 24876765861)) (node (lf 8740696625) (lf 34415147068) (lf 8740696625) (lf 8740696625)) (node (lf 117349) (lf 8387371615160356) (lf 117349) (lf 117349))) (node (node (lf 73231) (lf 26216558632) (lf 73231) (lf 73231)) (node (lf 6589011495) (lf 7895890450753576) (lf 6589011495) (lf 6589011495)) (node (lf 31329723081) (lf 17617454659592) (lf 31329723081) (lf 31329723081)) (node (lf 31871060172) (lf 8316454725253168) (lf 31871060172) (lf 31871060172))) (node (node (lf 14455020267667) (lf 10464719286288) (lf 14455020267667) (lf 14455020267667)) (node (lf 13217941772432) (lf 7895067696074806) (lf 13217941772432) (lf 13217941772432)) (node (lf 25469513) (lf 12668289180684) (lf 25469513) (lf 25469513)) (node (lf 128755) (lf 17624179727422) (lf 128755) (lf 128755))) (node (node (lf 25461265) (lf 7258858749180952) (lf 25461265) (lf 25461265)) (node (lf 16255308313) (lf 28486725716) (lf 16255308313) (lf 16255308313)) (node (lf 56994457) (lf 17614236567572) (lf 56994457) (lf 56994457)) (lf 207147))) (node (node (node (lf 43848327) (lf 211867) (lf 43848327) (lf 43848327)) (node (lf 87595) (lf 11978426833950) (lf 87595) (lf 87595)) (node (lf 17618139969720) (lf 6202225919532040) (lf 17618139969720) (lf 17618139969720)) (node (lf 60132005) (lf 17615851905062) (lf 60132005) (lf 60132005))) (node (node (lf 27821153927) (lf 17478143769646) (lf 27821153927) (lf 27821153927)) (node (lf 23802500775) (lf 7190141956287532) (lf 23802500775) (lf 23802500775)) (node (lf 8247326714725514) (lf 12113699413004) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34288291503) (lf 8390122004863024) (lf 34288291503) (lf 34288291503))) (node (node (lf 41758355) (lf 7048438636105744) (lf 41758355) (lf 41758355)) (node (lf 16020005) (lf 14044574554176) (lf 16020005) (lf 16020005)) (node (lf 15421268400272) (lf 14319173532684) (lf 15421268400272) (lf 15421268400272)) (node (lf 9024756340341950) (lf 17623922301032) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 8033879178167428) (lf 7893139524179992) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25550742698) (lf 28364526604) (lf 25550742698) (lf 25550742698)) (node (lf 128723) (lf 17617457805332) (lf 128723) (lf 128723)) (lf 202053))) (node (node (node (lf 20573393543) (lf 11222520970264) (lf 20573393543) (lf 20573393543)) (node (lf 6588487181) (lf 14040012199966) (lf 6588487181) (lf 6588487181)) (node (lf 8036632798268098) (lf 5992768952880136) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27562537) (lf 6626779413372970) (lf 27562537) (lf 27562537))) (node (node (lf 7259959083209862) (lf 17481633430600) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32128196263) (lf 8950872402335788) (lf 32128196263) (lf 32128196263)) (node (lf 16247379040970) (lf 12666410125324) (lf 16247379040970) (lf 16247379040970)) (node (lf 28615217) (lf 17617467242552) (lf 28615217) (lf 28615217))) (node (node (lf 29173822089) (lf 11976548834320) (lf 29173822089) (lf 29173822089)) (node (lf 24878343847) (lf 14045648296008) (lf 24878343847) (lf 24878343847)) (node (lf 15146928408724) (lf 6625951021549582) (lf 15146928408724) (lf 15146928408724)) (lf 209815)) (node (node (lf 8104935117636742) (lf 7472301445513240) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740695599) (lf 16246155302932) (lf 8740695599) (lf 8740695599)) (node (lf 49759) (lf 6696735035905060) (lf 49759) (lf 49759)) (lf 212309))))) (node (node (node (node (node (lf 5639) (lf 214359) (lf 5639) (lf 5639)) (node (lf 5513169417) (lf 7191376222523416) (lf 5513169417) (lf 5513169417)) (node (lf 17062723103) (lf 16246159497252) (lf 17062723103) (lf 17062723103)) (node (lf 114383) (lf 6626778608066596) (lf 114383) (lf 114383))) (node (node (lf 20573393541) (lf 13426107645976) (lf 20573393541) (lf 20573393541)) (node (lf 8199099917) (lf 14589768017950) (lf 8199099917) (lf 8199099917)) (node (lf 101959) (lf 8174200038640648) (lf 101959) (lf 101959)) (node (lf 31333140680) (lf 6627329169190954) (lf 31333140680) (lf 31333140680))) (node (node (lf 10876100109) (lf 14596229081166) (lf 10876100109) (lf 10876100109)) (node (lf 8386960926002318) (lf 14591647066156) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 6020121941324106766) (lf 15964957591564) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 25303290257456) (lf 17620151607352) (lf 25303290257456) (lf 25303290257456))) (node (node (lf 14868143221896) (lf 7894512839983120) (lf 14868143221896) (lf 14868143221896)) (node (lf 24878337687) (lf 14595404113992) (lf 24878337687) (lf 24878337687)) (node (lf 36375) (lf 8385169639098382) (lf 36375) (lf 36375)) (lf 201993))) (node (node (node (lf 83603) (lf 199017) (lf 83603) (lf 83603)) (node (lf 14105727497) (lf 8951419473799192) (lf 14105727497) (lf 14105727497)) (node (lf 66944695) (lf 14523746509872) (lf 66944695) (lf 66944695)) (node (lf 117411) (lf 6909078220601380) (lf 117411) (lf 117411))) (node (node (lf 44899979) (lf 14182426123294) (lf 44899979) (lf 44899979)) (node (lf 31855040165) (lf 7894516061208616) (lf 31855040165) (lf 31855040165)) (node (lf 28104298181) (lf 6627324605788168) (lf 28104298181) (lf 28104298181)) (node (lf 62772907) (lf 6627329974497328) (lf 62772907) (lf 62772907))) (node (node (lf 28089589385) (lf 34134097020) (lf 28089589385) (lf 28089589385)) (node (lf 25950510765) (lf 14591914453038) (lf 25950510765) (lf 25950510765)) (node (lf 13040393805) (lf 34404324364) (lf 13040393805) (lf 13040393805)) (node (lf 64874167) (lf 8389848737566780) (lf 64874167) (lf 64874167))) (node (node (lf 29846224526) (lf 15412522696720) (lf 29846224526) (lf 29846224526)) (node (lf 8739122713) (lf 14596209420366) (lf 8739122713) (lf 8739122713)) (node (lf 25473621) (lf 7331287736023054) (lf 25473621) (lf 25473621)) (lf 199973))) (node (node (node (lf 51712645) (lf 214393) (lf 51712645) (lf 51712645)) (node (lf 31317117577) (lf 8948396622106654) (lf 31317117577) (lf 31317117577)) (node (lf 17068593) (lf 34421712492) (lf 17068593) (lf 17068593)) (node (lf 55909) (lf 8319476771639332) (lf 55909) (lf 55909))) (node (node (lf 4865508142411944966) (lf 23128242220) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 6589009423) (lf 8952246255009832) (lf 6589009423) (lf 6589009423)) (node (lf 8177095005538440) (lf 17618528405512) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31869474988) (lf 8176266991667248) (lf 31869474988) (lf 31869474988))) (node (node (lf 40184453) (lf 6766276462525456) (lf 40184453) (lf 40184453)) (node (lf 30174771) (lf 14592988194870) (lf 30174771) (lf 30174771)) (node (lf 30253883085) (lf 15967641956364) (lf 30253883085) (lf 30253883085)) (node (lf 13449173917031518) (lf 17623375990852) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 84643) (lf 8947708622027800) (lf 84643) (lf 84643)) (node (lf 25818393768) (lf 34124396664) (lf 25818393768) (lf 25818393768)) (node (lf 63059) (lf 6486038971179028) (lf 63059) (lf 63059)) (lf 207153))) (node (node (node (lf 43855495) (lf 11221713563664) (lf 43855495) (lf 43855495)) (node (lf 5372023466279846922) (lf 7190827272011806) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 102083) (lf 7328538151626760) (lf 102083) (lf 102083)) (node (lf 62771943) (lf 17616925650982) (lf 62771943) (lf 62771943))) (node (node (lf 27824823947) (lf 14594341644352) (lf 27824823947) (lf 27824823947)) (node (lf 23802498703) (lf 13217257521196) (lf 23802498703) (lf 23802498703)) (node (lf 14649952781) (lf 16236883745804) (lf 14649952781) (lf 14649952781)) (node (lf 16455422287022) (lf 8316180115779634) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 78361) (lf 11564231970832) (lf 78361) (lf 78361)) (node (lf 31269) (lf 7895893671979072) (lf 31269) (lf 31269)) (node (lf 108227) (lf 15970863194124) (lf 108227) (lf 108227)) (lf 67501280)) (node (node (lf 5298136284355380230) (lf 11977621527576) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 96829) (lf 31730751500) (lf 96829) (lf 96829)) (node (lf 25475661) (lf 6626091413294116) (lf 25475661) (lf 25475661)) (lf 216393)))) (node (node (node (node (lf 69253) (lf 207763) (lf 69253) (lf 69253)) (node (lf 14105727527) (lf 13764328984600) (lf 14105727527) (lf 14105727527)) (node (lf 17062190623) (lf 14523476500522) (lf 17062190623) (lf 17062190623)) (node (lf 12391577405141072) (lf 8315628480913444) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 27022140041) (lf 26212364312) (lf 27022140041) (lf 27022140041)) (node (lf 6588484109) (lf 21238968350) (lf 6588484109) (lf 6588484109)) (node (lf 60661447) (lf 6696731277808648) (lf 60661447) (lf 60661447)) (node (lf 31333126312) (lf 17616926699562) (lf 31333126312) (lf 31333126312))) (node (node (lf 12853775) (lf 17482438736974) (lf 12853775) (lf 12853775)) (node (lf 12869165) (lf 17477865631788) (lf 12869165) (lf 12869165)) (node (lf 28105873039) (lf 12116920650764) (lf 28105873039) (lf 28105873039)) (node (lf 65922739) (lf 17623909718072) (lf 65922739) (lf 65922739))) (node (node (lf 112788) (lf 7895062595801104) (lf 112788) (lf 112788)) (node (lf 25683644055) (lf 26876112968) (lf 25683644055) (lf 25683644055)) (node (lf 114393) (lf 6485625849009166) (lf 114393) (lf 114393)) (lf 199949))) (node (node (node (lf 3412485) (lf 199021) (lf 3412485) (lf 3412485)) (node (lf 22726658697) (lf 20433661976) (lf 22726658697) (lf 22726658697)) (node (lf 34275684015) (lf 14526162962482) (lf 34275684015) (lf 34275684015)) (node (lf 118435) (lf 8386821859342372) (lf 118435) (lf 118435))) (node (node (lf 10346570253) (lf 15419376713758) (lf 10346570253) (lf 10346570253)) (node (lf 31859235493) (lf 7895065817026600) (lf 31859235493) (lf 31859235493)) (node (lf 31325523593) (lf 8175436989231112) (lf 31325523593) (lf 31325523593)) (node (lf 32823909) (lf 8316179847344176) (lf 32823909) (lf 32823909))) (node (node (lf 27955371144) (lf 6132545443344400) (lf 27955371144) (lf 27955371144)) (node (lf 25950510737) (lf 8952247060316206) (lf 25950510737) (lf 25950510737)) (node (lf 25469519) (lf 13080339177484) (lf 25469519) (lf 25469519)) (node (lf 31773241) (lf 17624179203132) (lf 31773241) (lf 31773241))) (node (node (lf 25443865) (lf 17474107537424) (lf 25443865) (lf 25443865)) (node (lf 17068585) (lf 8952251355283534) (lf 17068585) (lf 17068585)) (node (lf 31769177) (lf 17618529978382) (lf 31769177) (lf 31769177)) (lf 197927))) (node (node (node (lf 13491068014725) (lf 199555) (lf 13491068014725) (lf 13491068014725)) (node (lf 31321313929) (lf 7259821627168798) (lf 31321313929) (lf 31321313929)) (node (lf 25954185905) (lf 12662652016648) (lf 25954185905) (lf 25954185905)) (node (lf 51749) (lf 17624172911652) (lf 51749) (lf 51749))) (node (node (lf 4866635143709728262) (lf 14182430317614) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 6319525391) (lf 7189592200469548) (lf 6319525391) (lf 6319525391)) (node (lf 104011) (lf 17620139024392) (lf 104011) (lf 104011)) (node (lf 29138479) (lf 8177091625394224) (lf 29138479) (lf 29138479))) (node (node (lf 77335) (lf 7892176377756688) (lf 77335) (lf 77335)) (node (lf 16654588003474) (lf 8952248134058038) (lf 16654588003474) (lf 16654588003474)) (node (lf 30253883025) (lf 13081949796364) (lf 30253883025) (lf 30253883025)) (node (lf 34560931575) (lf 8319482677219408) (lf 34560931575) (lf 34560931575))) (node (node (lf 84517) (lf 7470652178059288) (lf 84517) (lf 84517)) (node (lf 25818386584) (lf 14523736024072) (lf 25818386584) (lf 25818386584)) (node (lf 114397) (lf 8315763772384276) (lf 114397) (lf 114397)) (lf 209815))) (node (node (node (lf 5509489161) (lf 13423689620496) (lf 5509489161) (lf 5509489161)) (node (lf 45438603) (lf 13215377424414) (lf 45438603) (lf 45438603)) (node (lf 10353936901) (lf 6625950216243208) (lf 10353936901) (lf 10353936901)) (node (lf 62770887) (lf 17617730960422) (lf 62770887) (lf 62770887))) (node (node (lf 27829018247) (lf 25812594752) (lf 27829018247) (lf 27829018247)) (node (lf 32124526223) (lf 13767012290604) (lf 32124526223) (lf 32124526223)) (node (lf 31863445189) (lf 12251944200204) (lf 31863445189) (lf 31863445189)) (node (lf 29153873) (lf 17620150034482) (lf 29153873) (lf 29153873))) (node (node (lf 5047131659050690568) (lf 7189451003418640) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 7664854567) (lf 15418965147712) (lf 7664854567) (lf 7664854567)) (node (lf 23374405) (lf 34420609036) (lf 23374405) (lf 23374405)) (lf 34560655552)) (node (node (lf 5299825684776764422) (lf 7190139271932952) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 32799277) (lf 14523469160462) (lf 32799277) (lf 32799277)) (node (lf 32815693) (lf 8174203796737060) (lf 32815693) (lf 32815693)) (lf 210255)))) (node (node (node (node (lf 99973) (lf 217441) (lf 99973) (lf 99973)) (node (lf 7663276581) (lf 14039206893592) (lf 7663276581) (lf 7663276581)) (node (lf 66945727) (lf 14525355555882) (lf 66945727) (lf 66945727)) (node (lf 17622443342032) (lf 17616119817252) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 7048438653193348) (lf 17480959458328) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14642600461) (lf 11842331105320) (lf 14642600461) (lf 14642600461)) (node (lf 14114132549) (lf 6626774849970184) (lf 14114132549) (lf 14114132549)) (node (lf 28628523) (lf 17618537318442) (lf 28628523) (lf 28628523))) (node (node (lf 10876099081) (lf 28505339988) (lf 10876099081) (lf 10876099081)) (node (lf 12869137) (lf 13217524908078) (lf 12869137) (lf 12869137)) (node (lf 32132402831) (lf 16240104983564) (lf 32132402831) (lf 32132402831)) (node (lf 64121) (lf 7331843665856572) (lf 64121) (lf 64121))) (node (node (lf 57768084) (lf 7262018771392528) (lf 57768084) (lf 57768084)) (node (lf 8668024526163094) (lf 14595942033484) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 108231) (lf 7330463102296078) (lf 108231) (lf 108231)) (lf 197903))) (node (node (node (lf 5511685) (lf 211313) (lf 5511685) (lf 5511685)) (node (lf 31319216807) (lf 6415121812836382) (lf 31319216807) (lf 31319216807)) (node (lf 98881) (lf 15971286831160) (lf 98881) (lf 98881)) (node (lf 124611) (lf 17617730436132) (lf 124611) (lf 124611))) (node (node (lf 9434640309819914) (lf 17476666063902) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 16243074880676) (lf 14041353328680) (lf 16243074880676) (lf 16243074880676)) (node (lf 31329718981) (lf 6909074462504968) (lf 31329718981) (lf 31329718981)) (node (lf 16805829165) (lf 6909079831214128) (lf 16805829165) (lf 16805829165))) (node (node (lf 13380115) (lf 7188076613873680) (lf 13380115) (lf 13380115)) (node (lf 25950507665) (lf 13218598649910) (lf 25950507665) (lf 25950507665)) (node (lf 25469517) (lf 16241447165964) (lf 25469517) (lf 25469517)) (node (lf 66975475) (lf 17623374417982) (lf 66975475) (lf 66975475))) (node (node (lf 17052177) (lf 6766277536267288) (lf 17052177) (lf 17052177)) (node (lf 31748649) (lf 15421648453716) (lf 31748649) (lf 31748649)) (node (lf 31765017) (lf 6274108103346196) (lf 31765017) (lf 31765017)) (lf 197931))) (node (node (node (lf 10231303) (lf 213919) (lf 10231303) (lf 10231303)) (node (lf 8175441434724488) (lf 7259959066123294) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 34544646833) (lf 16236078438408) (lf 34544646833) (lf 34544646833)) (node (lf 61196965) (lf 6697147621204006) (lf 61196965) (lf 61196965))) (node (node (lf 27821153931) (lf 26218131502) (lf 27821153931) (lf 27821153931)) (node (lf 8468057615) (lf 11980305882156) (lf 8468057615) (lf 8468057615)) (node (lf 61709003) (lf 17623897135112) (lf 61709003) (lf 61709003)) (node (lf 34288293551) (lf 8319478382252080) (lf 34288293551) (lf 34288293551))) (node (node (lf 41759383) (lf 6133644954980368) (lf 41759383) (lf 41759383)) (node (lf 31283) (lf 13769696645184) (lf 31283) (lf 31283)) (node (lf 30253879953) (lf 16243057784844) (lf 30253879953) (lf 30253879953)) (node (lf 34560929471) (lf 17623916009552) (lf 34560929471) (lf 34560929471))) (node (node (lf 30781297317) (lf 8948395816800280) (lf 30781297317) (lf 30781297317)) (node (lf 65895083) (lf 15352396292104) (lf 65895083) (lf 65895083)) (node (lf 114379) (lf 8316176089247764) (lf 114379) (lf 114379)) (lf 222127))) (node (node (node (lf 4757210232804084740) (lf 26210267152) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 88621) (lf 8950595645378590) (lf 88621) (lf 88621)) (node (lf 30789702341) (lf 8314800089090056) (lf 30789702341) (lf 30789702341)) (node (lf 119401) (lf 8390120662685734) (lf 119401) (lf 119401))) (node (node (lf 7259957204161670) (lf 17480969944128) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32128196267) (lf 7895341231806508) (lf 32128196267) (lf 32128196267)) (node (lf 31867640517) (lf 11429454825484) (lf 31867640517) (lf 31867640517)) (node (lf 29139505) (lf 6697974670850104) (lf 29139505) (lf 29139505))) (node (node (lf 24870464137) (lf 8948669620967440) (lf 24870464137) (lf 24870464137)) (node (lf 5588619149531696150) (lf 17480549988416) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 7755433910044820) (lf 6624851509913614) (lf 7755433910044820) (lf 7755433910044820)) (lf 201607)) (node (node (lf 6415535501558918) (lf 7050088977301528) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 96941) (lf 14524544479252) (lf 96941) (lf 96941)) (node (lf 58043085) (lf 6204153822991396) (lf 58043085) (lf 58043085)) (lf 218447)))) (node (node (node (node (lf 99975) (lf 200035) (lf 99975) (lf 99975)) (node (lf 14107824677) (lf 14176645848088) (lf 14107824677) (lf 14107824677)) (node (lf 25954180767) (lf 16246161070122) (lf 25954180767) (lf 25954180767)) (node (lf 118501) (lf 8316178236731428) (lf 118501) (lf 118501))) (node (node (lf 71179) (lf 13424767036446) (lf 71179) (lf 71179)) (node (lf 14645746189) (lf 11979769011240) (lf 14645746189) (lf 14645746189)) (node (lf 5912387943877872708) (lf 8174887233413128) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62248651) (lf 17623906048042) (lf 62248651) (lf 62248651))) (node (node (lf 12853769) (lf 30107564128) (lf 12853769) (lf 12853769)) (node (lf 12866065) (lf 7895341500241966) (lf 12866065) (lf 12866065)) (node (lf 8389164252630158) (lf 12942094390284) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 33354359) (lf 8317830725410876) (lf 33354359) (lf 33354359))) (node (node (lf 16530959) (lf 14175572106256) (lf 16530959) (lf 16530959)) (node (lf 17068599) (lf 8952251086848076) (lf 17068599) (lf 17068599)) (node (lf 114327) (lf 6626913094231054) (lf 114327) (lf 114327)) (lf 217369))) (node (node (node (lf 18098693) (lf 218023) (lf 18098693) (lf 18098693)) (node (lf 23800924809) (lf 7470652983365662) (lf 23800924809) (lf 23800924809)) (node (lf 17071673) (lf 34418292796) (lf 17071673) (lf 17071673)) (node (lf 28627557) (lf 8177090014781476) (lf 28627557) (lf 28627557))) (node (node (lf 6316368399) (lf 14041901471788) (lf 6316368399) (lf 6316368399)) (node (lf 8468586027) (lf 14591109146664) (lf 8468586027) (lf 8468586027)) (node (lf 29180138121) (lf 7331424369671176) (lf 29180138121) (lf 29180138121)) (node (lf 31871060140) (lf 8386823469955120) (lf 31871060140) (lf 31871060140))) (node (node (lf 76309) (lf 10464720334864) (lf 76309) (lf 76309)) (node (lf 13217941770384) (lf 13768354467894) (lf 13217941770384) (lf 13217941770384)) (node (lf 13040390673) (lf 34406425612) (lf 13040390673) (lf 13040390673)) (node (lf 128747) (lf 8177094309748804) (lf 128747) (lf 128747))) (node (node (lf 18979) (lf 7469964983286808) (lf 18979) (lf 18979)) (node (lf 25952612009) (lf 17483234340948) (lf 25952612009) (lf 25952612009)) (node (lf 59093705) (lf 6204151675507732) (lf 59093705) (lf 59093705)) (lf 208171))) (node (node (node (lf 52236935) (lf 215423) (lf 52236935) (lf 52236935)) (node (lf 6320051723) (lf 11978427882526) (lf 6320051723) (lf 6320051723)) (node (lf 17618139969712) (lf 6483700898339848) (lf 17618139969712) (lf 17618139969712)) (node (lf 118375) (lf 6627328632320038) (lf 118375) (lf 118375))) (node (node (lf 23529857679) (lf 15417633194038) (lf 23529857679) (lf 23529857679)) (node (lf 25682075307) (lf 7260510700989484) (lf 25682075307) (lf 25682075307)) (node (lf 105037) (lf 12663457324044) (lf 105037) (lf 105037)) (node (lf 32138698415) (lf 17623907620912) (lf 32138698415) (lf 32138698415))) (node (node (lf 41758343) (lf 7189176125509648) (lf 41758343) (lf 41758343)) (node (lf 31289) (lf 14044575602752) (lf 31289) (lf 31289)) (node (lf 15421268398224) (lf 16243326221324) (lf 15421268398224) (lf 15421268398224)) (node (lf 9024756338244798) (lf 17624190737512) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 15690632610948) (lf 11840182573080) (lf 15690632610948) (lf 15690632610948)) (node (lf 33604335794) (lf 28366102540) (lf 33604335794) (lf 33604335794)) (node (lf 128715) (lf 17620142170132) (lf 128715) (lf 128715)) (lf 209221))) (node (node (node (lf 22720877191) (lf 13421544225816) (lf 22720877191) (lf 22720877191)) (node (lf 14642600491) (lf 14177450105886) (lf 14642600491) (lf 14642600491)) (node (lf 7473132551373956) (lf 6203875186985992) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 16267907625) (lf 7330466860392490) (lf 16267907625) (lf 16267907625))) (node (node (lf 74257) (lf 14595960645708) (lf 74257) (lf 74257)) (node (lf 32123997839) (lf 14179329154092) (lf 32123997839) (lf 32123997839)) (node (lf 16247378252996) (lf 12941289080844) (lf 16247378252996) (lf 16247378252996)) (node (lf 27566641) (lf 8317005554812984) (lf 27566641) (lf 27566641))) (node (node (lf 12664958429320) (lf 7893825645210640) (lf 12664958429320) (lf 12664958429320)) (node (lf 24878343831) (lf 14045649344584) (lf 24878343831) (lf 24878343831)) (node (lf 45639) (lf 6696319766251534) (lf 45639) (lf 45639)) (lf 218023)) (node (node (lf 8104935922943110) (lf 7894513913724952) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740695583) (lf 34418272276) (lf 8740695583) (lf 8740695583)) (node (lf 48719) (lf 8174478674646052) (lf 48719) (lf 48719)) (lf 214357))))) (node (node (node (node (node (lf 34311) (lf 217431) (lf 34311) (lf 34311)) (node (lf 14103629349) (lf 7472851201331224) (lf 14103629349) (lf 14103629349)) (node (lf 8470158879) (lf 34415134756) (lf 8470158879) (lf 8470158879)) (node (lf 130783) (lf 6908253586874404) (lf 130783) (lf 130783))) (node (node (lf 22720877189) (lf 14182424550424) (lf 22720877189) (lf 22720877189)) (node (lf 14645746219) (lf 15414400696350) (lf 14645746219) (lf 14645746219)) (node (lf 20746823) (lf 17614501858312) (lf 20746823) (lf 20746823)) (node (lf 31333140648) (lf 6908804147998762) (lf 31333140648) (lf 31333140648))) (node (node (lf 4464137) (lf 15420862808142) (lf 4464137) (lf 4464137)) (node (lf 8386960790473870) (lf 15416279744556) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 6020685853485732878) (lf 16239836547084) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 124531) (lf 8319479455993912) (lf 124531) (lf 124531))) (node (node (lf 14868143220872) (lf 13213498376208) (lf 14868143220872) (lf 14868143220872)) (node (lf 33200369319) (lf 14595405162568) (lf 33200369319) (lf 33200369319)) (node (lf 60951) (lf 17614234994702) (lf 60951) (lf 60951)) (lf 206089))) (node (node (node (lf 99987) (lf 201065) (lf 99987) (lf 99987)) (node (lf 14107824649) (lf 15413595389976) (lf 14107824649) (lf 14107824649)) (node (lf 50159263) (lf 14524551819312) (lf 50159263) (lf 50159263)) (node (lf 120551) (lf 7331290688813092) (lf 120551) (lf 120551))) (node (node (lf 53288587) (lf 14590448019486) (lf 53288587) (lf 53288587)) (node (lf 25413638821) (lf 13216719601704) (lf 25413638821) (lf 25413638821)) (node (lf 31325523653) (lf 6697693350490120) (lf 31325523653) (lf 31325523653)) (node (lf 65918635) (lf 6697698719199280) (lf 65918635) (lf 65918635))) (node (node (lf 28097979023) (lf 34142485628) (lf 28097979023) (lf 28097979023)) (node (lf 23802501777) (lf 14591915501614) (lf 23802501777) (lf 23802501777)) (node (lf 21274189) (lf 12255702310924) (lf 21274189) (lf 21274189)) (node (lf 66973415) (lf 17623373893692) (lf 66973415) (lf 66973415))) (node (node (lf 15281266961550) (lf 8952243033784336) (lf 15281266961550) (lf 15281266961550)) (node (lf 16257413687) (lf 14596210468942) (lf 16257413687) (lf 16257413687)) (node (lf 23374409) (lf 8316450161850382) (lf 23374409) (lf 23374409)) (lf 202021))) (node (node (node (lf 43330181) (lf 215971) (lf 43330181) (lf 43330181)) (node (lf 24876765833) (lf 6133921711937566) (lf 24876765833) (lf 24876765833)) (node (lf 11263474171670576) (lf 9776422983688) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 28625477) (lf 17623367602212) (lf 28625477) (lf 28625477))) (node (node (lf 4866634042318787590) (lf 26217609260) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 14911036967) (lf 22581145640) (lf 14911036967) (lf 14911036967)) (node (lf 8177644761352328) (lf 8177086256685064) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 122479) (lf 8317004481071152) (lf 122479) (lf 122479))) (node (node (lf 55915157) (lf 7047751441333264) (lf 55915157) (lf 55915157)) (node (lf 48064147) (lf 14592989243446) (lf 48064147) (lf 48064147)) (node (lf 28105874065) (lf 16242520911884) (lf 28105874065) (lf 28105874065)) (node (lf 13449173917023294) (lf 8390124689217604) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 85667) (lf 6133646028722200) (lf 85667) (lf 85667)) (node (lf 25818393752) (lf 14519709476872) (lf 25818393752) (lf 25818393752)) (node (lf 63051) (lf 8315626333429780) (lf 63051) (lf 63051)) (lf 210231))) (node (node (node (lf 52252295) (lf 13420736819216) (lf 52252295) (lf 52252295)) (node (lf 10492233063875594) (lf 7261196016713758) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 104131) (lf 5851894024521736) (lf 104131) (lf 104131)) (node (lf 64869095) (lf 8175715893671974) (lf 64869095) (lf 64869095))) (node (node (lf 27829018251) (lf 14594751899712) (lf 27829018251) (lf 27829018251)) (node (lf 32124526247) (lf 7191378906877996) (lf 32124526247) (lf 32124526247)) (node (lf 5984586550283113540) (lf 34396969996) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17486886575278) (lf 17616928796722) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 6564361) (lf 8948394743058448) (lf 6564361) (lf 6564361)) (node (lf 31253) (lf 14594330372160) (lf 31253) (lf 31253)) (node (lf 124627) (lf 16245742149644) (lf 124627) (lf 124627)) (lf 67501248)) (node (node (lf 5299825684777029154) (lf 11977622576152) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17070637) (lf 67216908) (lf 17070637) (lf 17070637)) (node (lf 32817757) (lf 6696460157996068) (lf 32817757) (lf 32817757)) (lf 211277)))) (node (node (node (node (lf 71301) (lf 211297) (lf 71301) (lf 71301)) (node (lf 7661178377) (lf 8950594840072216) (lf 7661178377) (lf 7661178377)) (node (lf 50691767) (lf 14523744937002) (lf 50691767) (lf 50691767)) (node (lf 9022690991124688) (lf 17615851380772) (lf 9022690991124688) (lf 9022690991124688))) (node (node (lf 27022144137) (lf 21917399064) (lf 27022144137) (lf 27022144137)) (node (lf 14642600485) (lf 17475986583582) (lf 14642600485) (lf 14642600485)) (node (lf 54365831) (lf 7330049980126216) (lf 54365831) (lf 54365831)) (node (lf 31332602024) (lf 8316453919946794) (lf 31332602024) (lf 31332602024))) (node (node (lf 10884489743) (lf 15421659725908) (lf 10884489743) (lf 10884489743)) (node (lf 6589010449) (lf 17477865633836) (lf 6589010449) (lf 6589010449)) (node (lf 32132931271) (lf 12666678561804) (lf 32132931271) (lf 32132931271)) (node (lf 17212950553778) (lf 17624178154552) (lf 17212950553778) (lf 17212950553778))) (node (node (lf 57768084) (lf 13763254194192) (lf 57768084) (lf 57768084)) (node (lf 33201942183) (lf 17481623728200) (lf 33201942183) (lf 33201942183)) (node (lf 111303) (lf 6486038165872654) (lf 111303) (lf 111303)) (lf 203021))) (node (node (node (lf 5509637) (lf 207213) (lf 5509637) (lf 5509637)) (node (lf 31317118629) (lf 17475181277208) (lf 31317118629) (lf 31317118629)) (node (lf 34275683999) (lf 15971285258290) (lf 34275683999) (lf 34275683999)) (node (lf 124651) (lf 17617461999652) (lf 124651) (lf 124651))) (node (node (lf 9432437527680004) (lf 26213937182) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 12942929384612) (lf 13766475419688) (lf 12942929384612) (lf 12942929384612)) (node (lf 29180138181) (lf 8316174478635016) (lf 29180138181) (lf 29180138181)) (node (lf 32823885) (lf 8386548592046128) (lf 32823885) (lf 32823885))) (node (node (lf 14317311564936) (lf 6414020422152208) (lf 14317311564936) (lf 14317311564936)) (node (lf 25950509737) (lf 23386452014) (lf 25950509737) (lf 25950509737)) (node (lf 21274129) (lf 13492657610764) (lf 21274129) (lf 21274129)) (node (lf 13237654827085880) (lf 7331843934292030) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 17055249) (lf 5921852599843864) (lf 17055249) (lf 17055249)) (node (lf 17068569) (lf 27681419342) (lf 17068569) (lf 17068569)) (node (lf 25473561) (lf 8177087061991438) (lf 25473561) (lf 25473561)) (lf 200999))) (node (node (node (lf 69127) (lf 201607) (lf 69127) (lf 69127)) (node (lf 6486041818646664) (lf 11840987879454) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 34544647865) (lf 13074970449928) (lf 34544647865) (lf 34544647865)) (node (lf 26511909) (lf 6485629070234662) (lf 26511909) (lf 26511909))) (node (node (lf 4866635143709463558) (lf 14591925725230) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 14910510631) (lf 7259960945171500) (lf 14910510631) (lf 14910510631)) (node (lf 20748875) (lf 8389841758244872) (lf 20748875) (lf 20748875)) (node (lf 17074789935) (lf 8317829114798128) (lf 17074789935) (lf 17074789935))) (node (node (lf 14430743) (lf 10877036149776) (lf 14430743) (lf 14430743)) (node (lf 14968341) (lf 24460193846) (lf 14968341) (lf 14968341)) (node (lf 30253882057) (lf 13494268229644) (lf 30253882057) (lf 30253882057)) (node (lf 34560931567) (lf 8389851421921360) (lf 34560931567) (lf 34560931567))) (node (node (lf 11817509) (lf 7892864646271000) (lf 11817509) (lf 11817509)) (node (lf 50166451) (lf 14524541333512) (lf 50166451) (lf 50166451)) (node (lf 113363) (lf 17616115622932) (lf 113363) (lf 113363)) (lf 211265))) (node (node (node (lf 9804456457) (lf 13426105548816) (lf 9804456457) (lf 9804456457)) (node (lf 61692587) (lf 13215378472990) (lf 61692587) (lf 61692587)) (node (lf 5840188786643076100) (lf 6907425195051016) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62770855) (lf 8177090283216934) (lf 62770855) (lf 62770855))) (node (node (lf 27829026447) (lf 26222850112) (lf 27829026447) (lf 27829026447)) (node (lf 23533014671) (lf 13767013339180) (lf 23533014671) (lf 23533014671)) (node (lf 29717011141) (lf 12664262633484) (lf 29717011141) (lf 29717011141)) (node (lf 29153841) (lf 8390122273298482) (lf 29153841) (lf 29153841))) (node (node (lf 20574972553) (lf 7259819748120592) (lf 20574972553) (lf 20574972553)) (node (lf 8470687271) (lf 8952249476235328) (lf 8470687271) (lf 8470687271)) (node (lf 22317589) (lf 16386939738124) (lf 22317589) (lf 22317589)) (lf 67485888)) (node (node (lf 24607806119) (lf 7893826718952472) (lf 24607806119) (lf 24607806119)) (node (lf 21732014455340) (lf 14522128550932) (lf 21732014455340) (lf 21732014455340)) (node (lf 59095765) (lf 8314941286140964) (lf 59095765) (lf 59095765)) (lf 213327)))) (node (node (node (node (lf 71303) (lf 218465) (lf 71303) (lf 71303)) (node (lf 6587435529) (lf 8950869717981208) (lf 6587435529) (lf 6587435529)) (node (lf 25954184879) (lf 14526160865322) (lf 25954184879) (lf 25954184879)) (node (lf 54885) (lf 6627328363884580) (lf 54885) (lf 54885))) (node (node (lf 7048439726935172) (lf 13423424854046) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8199096845) (lf 7189591663598632) (lf 8199096845) (lf 8199096845)) (node (lf 10890807817) (lf 6697143594672136) (lf 10890807817) (lf 10890807817)) (node (lf 29152811) (lf 17620147937322) (lf 29152811) (lf 29152811))) (node (node (lf 12853773) (lf 17483252431956) (lf 12853773) (lf 12853773)) (node (lf 17064493) (lf 7895066622332974) (lf 17064493) (lf 17064493)) (node (lf 8389164252632262) (lf 34403273740) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62037) (lf 8176268602279996) (lf 62037) (lf 62037))) (node (node (lf 81439) (lf 7895337473710096) (lf 81439) (lf 81439)) (node (lf 8668436978551958) (lf 8951426453121100) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126675) (lf 8315625528123406) (lf 126675) (lf 126675)) (lf 200975))) (node (node (node (lf 9705989) (lf 213361) (lf 9705989) (lf 9705989)) (node (lf 24874667657) (lf 6766965536346142) (lf 24874667657) (lf 24874667657)) (node (lf 8740698673) (lf 16246164740152) (lf 8740698673) (lf 8740698673)) (node (lf 124579) (lf 7331840444631076) (lf 124579) (lf 124579))) (node (node (lf 9434640309031940) (lf 17480961031198) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 16243075668644) (lf 14041354377256) (lf 16243075668644) (lf 16243075668644)) (node (lf 29178038921) (lf 7331286930716680) (lf 29178038921) (lf 29178038921)) (node (lf 6561611424266754092) (lf 7331292299425840) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 39660179) (lf 7469551592681488) (lf 39660179) (lf 39660179)) (node (lf 13217941772456) (lf 13218599698486) (lf 13217941772456) (lf 13217941772456)) (node (lf 13040392721) (lf 16378886643724) (lf 13040392721) (lf 13040392721)) (node (lf 66975467) (lf 8390123883911230) (lf 66975467) (lf 66975467))) (node (node (lf 25440785) (lf 7047752515075096) (lf 25440785) (lf 25440785)) (node (lf 31748633) (lf 15421649502292) (lf 31748633) (lf 31748633)) (node (lf 59093717) (lf 6485214337452052) (lf 59093717) (lf 59093717)) (lf 199979))) (node (node (node (lf 37556871) (lf 215421) (lf 37556871) (lf 37556871)) (node (lf 8175442375036040) (lf 7471065300229150) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 34544644785) (lf 34395396104) (lf 34544644785) (lf 34544644785)) (node (lf 62245573) (lf 7330466323521574) (lf 62245573) (lf 62245573))) (node (node (lf 21378702983) (lf 23396677678) (lf 21378702983) (lf 21378702983)) (node (lf 14910508559) (lf 11980306930732) (lf 14910508559) (lf 14910508559)) (node (lf 53843595) (lf 17624165571592) (lf 53843595) (lf 53843595)) (node (lf 32139746991) (lf 8389847126954032) (lf 32139746991) (lf 32139746991))) (node (node (lf 40185479) (lf 6415119933788176) (lf 40185479) (lf 40185479)) (node (lf 26149) (lf 13769697693760) (lf 26149) (lf 26149)) (node (lf 15421268400328) (lf 16380497262604) (lf 15421268400328) (lf 15421268400328)) (node (lf 34560925375) (lf 17624184446032) (lf 34560925375) (lf 34560925375))) (node (node (lf 11842341913732) (lf 6133920906631192) (lf 11842341913732) (lf 11842341913732)) (node (lf 50161323) (lf 28358748172) (lf 50161323) (lf 50161323)) (node (lf 128735) (lf 17616920932372) (lf 128735) (lf 128735)) (lf 198981))) (node (node (node (lf 4758337232222555140) (lf 21915301904) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6588487205) (lf 7895339352758302) (lf 6588487205) (lf 6588487205)) (node (lf 30788651653) (lf 8385168833792008) (lf 30788651653) (lf 30788651653)) (node (lf 31773257) (lf 17623904999462) (lf 31773257) (lf 31773257))) (node (node (lf 7259959083474570) (lf 14045667956808) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32123999887) (lf 14041890199596) (lf 32123999887) (lf 32123999887)) (node (lf 15146256012484) (lf 11704333781004) (lf 15146256012484) (lf 15146256012484)) (node (lf 28627537) (lf 8175718309591096) (lf 28627537) (lf 28627537))) (node (node (lf 29165431433) (lf 7893275889392656) (lf 29165431433) (lf 29165431433)) (node (lf 5588619561984085014) (lf 7262026287585352) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 15147331855508) (lf 5851894829828110) (lf 15147331855508) (lf 15147331855508)) (lf 203659)) (node (node (lf 8104935923207842) (lf 7190826466705432) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 50690733) (lf 14526155098132) (lf 50690733) (lf 50690733)) (node (lf 113365) (lf 6485628801799204) (lf 113365) (lf 113365)) (lf 221519)))) (node (node (node (node (lf 75403) (lf 202083) (lf 75403) (lf 75403)) (node (lf 14103628297) (lf 7895888303269912) (lf 14103628297) (lf 14103628297)) (node (lf 34276212399) (lf 16383600024618) (lf 34276212399) (lf 34276212399)) (node (lf 120549) (lf 8386546981433380) (lf 120549) (lf 120549))) (node (node (lf 3938827) (lf 13426109218846) (lf 3938827) (lf 3938827)) (node (lf 23801976485) (lf 11979770059816) (lf 23801976485) (lf 23801976485)) (node (lf 5911824443228325896) (lf 8315624722817032) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62248619) (lf 17624174484522) (lf 62248619) (lf 62248619))) (node (node (lf 21242377) (lf 30115952736) (lf 21242377) (lf 21242377)) (node (lf 17064465) (lf 7895478939196462) (lf 17064465) (lf 17064465)) (node (lf 8389164117101710) (lf 13079533868044) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31780407) (lf 8388199470112828) (lf 31780407) (lf 31780407))) (node (node (lf 5155429569463331854) (lf 14587887921168) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 14970409) (lf 27412983884) (lf 14970409) (lf 14970409)) (node (lf 102039) (lf 8175437794537486) (lf 102039) (lf 102039)) (lf 218393))) (node (node (node (lf 18106885) (lf 219505) (lf 18106885) (lf 18106885)) (node (lf 31319216805) (lf 7892865451577374) (lf 31319216805) (lf 31319216805)) (node (lf 17071665) (lf 16246167885892) (lf 17071665) (lf 17071665)) (node (lf 53861) (lf 8317827504185380) (lf 53861) (lf 53861))) (node (node (lf 10611335695) (lf 14594746656812) (lf 10611335695) (lf 10611335695)) (node (lf 6589011471) (lf 14591110195240) (lf 6589011471) (lf 6589011471)) (node (lf 31327621769) (lf 17617723096072) (lf 31327621769) (lf 31327621769)) (node (lf 16317982808236) (lf 17617465145392) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 22295061) (lf 5921851526102032) (lf 22295061) (lf 22295061)) (node (lf 13217941246096) (lf 7895342573983798) (lf 13217941246096) (lf 13217941246096)) (node (lf 21271057) (lf 12943973445644) (lf 21271057) (lf 21271057)) (node (lf 32823869) (lf 8388200543854660) (lf 32823869) (lf 32823869))) (node (node (lf 20003) (lf 7892177451498520) (lf 20003) (lf 20003)) (node (lf 25952611993) (lf 30097338464) (lf 25952611993) (lf 25952611993)) (node (lf 59093657) (lf 8315214016566292) (lf 59093657) (lf 59093657)) (lf 198961))) (node (node (node (lf 39657095) (lf 217471) (lf 39657095) (lf 39657095)) (node (lf 14373640747) (lf 7893827524258846) (lf 14373640747) (lf 14373640747)) (node (lf 17618139443376) (lf 6694807132445704) (lf 17618139443376) (lf 17618139443376)) (node (lf 29151847) (lf 6697697377021990) (lf 29151847) (lf 29151847))) (node (node (lf 27824824975) (lf 24470419510) (lf 27824824975) (lf 27824824975)) (node (lf 23802500751) (lf 12530062748716) (lf 23802500751) (lf 23802500751)) (node (lf 14651005509) (lf 12938336279564) (lf 14651005509) (lf 14651005509)) (node (lf 34288279215) (lf 17624176057392) (lf 34288279215) (lf 34288279215))) (node (node (lf 48053911) (lf 7259544870211600) (lf 48053911) (lf 48053911)) (node (lf 29221) (lf 8950875086690368) (lf 29221) (lf 29221)) (node (lf 15421267873936) (lf 34409577484) (lf 15421267873936) (lf 15421267873936)) (node (lf 9024755801373886) (lf 17624191786092) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 15691169481860) (lf 11840183621656) (lf 15691169481860) (lf 15691169481860)) (node (lf 33604335786) (lf 28366627852) (lf 33604335786) (lf 33604335786)) (node (lf 17209723299018) (lf 17623900280852) (lf 17209723299018) (lf 17209723299018)) (lf 211273))) (node (node (node (lf 22722974343) (lf 11979106311192) (lf 22722974343) (lf 22722974343)) (node (lf 8199099941) (lf 14177451154462) (lf 8199099941) (lf 8199099941)) (node (lf 8036082504795268) (lf 6485350165793800) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 6489412817325690920) (lf 8315629286219818) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 2285640201) (lf 15420594372684) (lf 2285640201) (lf 2285640201)) (node (lf 32128196239) (lf 14179330202668) (lf 32128196239) (lf 32128196239)) (node (lf 16247379040964) (lf 13078728558604) (lf 16247379040964) (lf 16247379040964)) (node (lf 25303559753808) (lf 17618540988472) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 14863981684872) (lf 12526303603728) (lf 14863981684872) (lf 14863981684872)) (node (lf 33200369331) (lf 7473269960645704) (lf 33200369331) (lf 33200369331)) (node (lf 61017) (lf 6907426000357390) (lf 61017) (lf 61017)) (lf 220075)) (node (node (lf 86569) (lf 13214572118040) (lf 86569) (lf 86569)) (node (lf 17062723127) (lf 14522669618212) (lf 17062723127) (lf 17062723127)) (node (lf 65119) (lf 8315216164049956) (lf 65119) (lf 65119)) (lf 217429))))) (node (node (node (node (node (lf 34315) (lf 218455) (lf 34315) (lf 34315)) (node (lf 7663276583) (lf 7895063669542936) (lf 7663276583) (lf 7663276583)) (node (lf 17062194735) (lf 34418280484) (lf 17062194735) (lf 17062194735)) (node (lf 114335) (lf 7330466055086116) (lf 114335) (lf 114335))) (node (node (lf 22722978441) (lf 15419375140888) (lf 22722978441) (lf 22722978441)) (node (lf 14641550861) (lf 15414401744926) (lf 14641550861) (lf 14641550861)) (node (lf 54366919) (lf 6204150064894984) (lf 54366919) (lf 54366919)) (node (lf 16042568028328) (lf 8175441552633898) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 6581132809) (lf 27700031566) (lf 6581132809) (lf 6581132809)) (node (lf 90673) (lf 15416280793132) (lf 90673) (lf 90673)) (node (lf 6020685853485730830) (lf 16377276024844) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 58931) (lf 17623372845112) (lf 58931) (lf 58931))) (node (node (lf 58030741) (lf 13213499424784) (lf 58030741) (lf 58030741)) (node (lf 25683650215) (lf 15420037840968) (lf 25683650215) (lf 25683650215)) (node (lf 6165082517612825622) (lf 6203875992292366) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 208137))) (node (node (node (lf 6836920372497540) (lf 207209) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 23800925861) (lf 15413596438552) (lf 23800925861) (lf 23800925861)) (node (lf 66944687) (lf 15971284734000) (lf 66944687) (lf 66944687)) (node (lf 124647) (lf 8175715625236516) (lf 124647) (lf 124647))) (node (node (lf 53302923) (lf 14594742986782) (lf 53302923) (lf 53302923)) (node (lf 31856089765) (lf 13216720650280) (lf 31856089765) (lf 31856089765)) (node (lf 31327621831) (lf 6908799584595976) (lf 31327621831) (lf 31327621831)) (node (lf 61707947) (lf 7331017421516848) (lf 61707947) (lf 61707947))) (node (node (lf 28097979017) (lf 5569595485728784) (lf 28097979017) (lf 28097979017)) (node (lf 25950510761) (lf 15416548180014) (lf 25950510761) (lf 25950510761)) (node (lf 13040393801) (lf 12668020744204) (lf 13040393801) (lf 13040393801)) (node (lf 66973367) (lf 8390123615475772) (lf 66973367) (lf 66973367))) (node (node (lf 8139281) (lf 19359920144) (lf 8139281) (lf 8139281)) (node (lf 16255315497) (lf 15420843147342) (lf 16255315497) (lf 16255315497)) (node (lf 31765077) (lf 17617456232462) (lf 31765077) (lf 31765077)) (lf 207141))) (node (node (node (lf 51718789) (lf 217465) (lf 51718789) (lf 51718789)) (node (lf 31321318057) (lf 7048715393062942) (lf 31321318057) (lf 31321318057)) (node (lf 25954187953) (lf 11288257239048) (lf 25954187953) (lf 25954187953)) (node (lf 28625445) (lf 8390120394250276) (lf 28625445) (lf 28625445))) (node (node (lf 4866635141830415366) (lf 13426113413166) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8468585999) (lf 17477328760872) (lf 8468585999) (lf 8468585999)) (node (lf 8177645701663880) (lf 8317823746088968) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33349199) (lf 8387373225773104) (lf 33349199) (lf 33349199))) (node (node (lf 55913093) (lf 7258857675439120) (lf 55913093) (lf 55913093)) (node (lf 63794867) (lf 15417621921846) (lf 63794867) (lf 63794867)) (node (lf 30253883081) (lf 16379960389644) (lf 30253883081) (lf 30253883081)) (node (lf 13449173914926142) (lf 17623912863812) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 87715) (lf 6766964731039768) (lf 87715) (lf 87715)) (node (lf 24878076056) (lf 14522662278152) (lf 24878076056) (lf 24878076056)) (node (lf 63003) (lf 17615847186452) (lf 63003) (lf 63003)) (lf 214327))) (node (node (node (lf 6977933276680327) (lf 11222518873104) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10492233332311050) (lf 7472302250819614) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 100933) (lf 6203737748031496) (lf 100933) (lf 100933)) (node (lf 61198023) (lf 8316453383075878) (lf 61198023) (lf 61198023))) (node (node (lf 23529856647) (lf 15418975371328) (lf 23529856647) (lf 23529856647)) (node (lf 25682075279) (lf 7261747651579948) (lf 25682075279) (lf 25682075279)) (node (lf 5984586550283113484) (lf 11702186289164) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17486885526702) (lf 7331292567861298) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 7656974857) (lf 6133919832889360) (lf 7656974857) (lf 7656974857)) (node (lf 18965) (lf 14594331420736) (lf 18965) (lf 18965)) (node (lf 108179) (lf 34414305292) (lf 108179) (lf 108179)) (lf 34560655552)) (node (node (lf 5299825134215644166) (lf 6767926803721240) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 32801341) (lf 67223052) (lf 32801341) (lf 32801341)) (node (lf 24422989) (lf 6907566392101924) (lf 24422989) (lf 24422989)) (lf 212301)))) (node (node (node (node (lf 75397) (lf 213345) (lf 75397) (lf 75397)) (node (lf 14107824679) (lf 7895338547451928) (lf 14107824679) (lf 14107824679)) (node (lf 50691759) (lf 14524550246442) (lf 50691759) (lf 50691759)) (node (lf 15491736383696) (lf 6486178557617188) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 5921439234722948) (lf 26212366360) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8200149517) (lf 17475986585630) (lf 8200149517) (lf 8200149517)) (node (lf 8106588688450694) (lf 17615038731272) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 120427) (lf 17617463572522) (lf 120427) (lf 120427))) (node (node (lf 4463113) (lf 15421668114516) (lf 4463113) (lf 4463113)) (node (lf 12869161) (lf 7893829671742510) (lf 12869161) (lf 12869161)) (node (lf 32132931215) (lf 12941557517324) (lf 32132931215) (lf 32132931215)) (node (lf 62067) (lf 8316593774820412) (lf 62067) (lf 62067))) (node (node (lf 112828) (lf 13763255242768) (lf 112828) (lf 112828)) (node (lf 6697699689188502) (lf 7895482965728332) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 126681) (lf 6626775655276558) (lf 126681) (lf 126681)) (lf 206093))) (node (node (node (lf 9703941) (lf 209261) (lf 9703941) (lf 9703941)) (node (lf 24876765863) (lf 17475181279256) (lf 24876765863) (lf 24876765863)) (node (lf 34275679903) (lf 16246163167282) (lf 34275679903) (lf 34275679903)) (node (lf 120515) (lf 7331428127767588) (lf 120515) (lf 120515))) (node (node (lf 9434636550935556) (lf 21918971934) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 16241464267940) (lf 7473128226723880) (lf 16241464267940) (lf 16241464267940)) (node (lf 31327621829) (lf 8386543223336968) (lf 31327621829) (lf 31327621829)) (node (lf 32823853) (lf 17616928272432) (lf 32823853) (lf 32823853))) (node (node (lf 27963499150) (lf 6765864145661968) (lf 27963499150) (lf 27963499150)) (node (lf 23801975441) (lf 17478134069294) (lf 23801975441) (lf 23801975441)) (node (lf 13040392777) (lf 14317294477324) (lf 13040392777) (lf 13040392777)) (node (lf 128635) (lf 17618542561342) (lf 128635) (lf 128635))) (node (node (lf 25443857) (lf 6062590089247768) (lf 25443857) (lf 25443857)) (node (lf 31752761) (lf 17482429034574) (lf 31752761) (lf 31752761)) (node (lf 31765065) (lf 17620140597262) (lf 31765065) (lf 31765065)) (lf 202023))) (node (node (node (lf 3936775) (lf 211325) (lf 3936775) (lf 3936775)) (node (lf 8175442375036068) (lf 11840988928030) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 34544647857) (lf 13487288883208) (lf 34544647857) (lf 34544647857)) (node (lf 62247653) (lf 17615046595622) (lf 62247653) (lf 62247653))) (node (node (lf 21378702987) (lf 14594747181102) (lf 21378702987) (lf 21378702987)) (node (lf 14914706987) (lf 7471067179277356) (lf 14914706987) (lf 14914706987)) (node (lf 28088907) (lf 17623360262152) (lf 28088907) (lf 28088907)) (node (lf 6597710727469374510) (lf 8388197859500080) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 14433815) (lf 10877037198352) (lf 14433815) (lf 14433815)) (node (lf 29235) (lf 7472856570040384) (lf 29235) (lf 29235)) (node (lf 28105347729) (lf 14318905096204) (lf 28105347729) (lf 28105347729)) (node (lf 34560931519) (lf 17623379136592) (lf 34560931519) (lf 34560931519))) (node (node (lf 5263725831013024772) (lf 11565304664088) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50166443) (lf 15349175054344) (lf 50166443) (lf 50166443)) (node (lf 113355) (lf 6627326216400916) (lf 113355) (lf 113355)) (lf 219457))) (node (node (node (lf 9808650761) (lf 15419373043728) (lf 9808650761) (lf 9808650761)) (node (lf 45962891) (lf 13765133242398) (lf 45962891) (lf 45962891)) (node (lf 5840189336398889988) (lf 7329637663262728) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64868007) (lf 17620146888742) (lf 64868007) (lf 64868007))) (node (node (lf 6132957785691270) (lf 25812596800) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32123999911) (lf 8950597524426796) (lf 32123999911) (lf 32123999911)) (node (lf 31864494789) (lf 16237689055244) (lf 31864494789) (lf 31864494789)) (node (lf 29151825) (lf 17623908145202) (lf 29151825) (lf 29151825))) (node (node (lf 24870465173) (lf 11839108831248) (lf 24870465173) (lf 24870465173)) (node (lf 8470160935) (lf 25802371136) (lf 8470160935) (lf 8470160935)) (node (lf 6128138514200037396) (lf 34421659660) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 199555)) (node (node (lf 23532490375) (lf 12527377345560) (lf 23532490375) (lf 23532490375)) (node (lf 50690733) (lf 14522665423892) (lf 50690733) (lf 50690733)) (node (lf 59095757) (lf 8385310030842916) (lf 59095757) (lf 59095757)) (lf 215375)))) (node (node (node (node (lf 75399) (lf 220075) (lf 75399) (lf 75399)) (node (lf 14105727525) (lf 7473263518194712) (lf 14105727525) (lf 14105727525)) (node (lf 25954184863) (lf 14527771484202) (lf 25954184863) (lf 25954184863)) (node (lf 54887) (lf 7331015810904100) (lf 54887) (lf 54887))) (node (node (lf 7048439728771718) (lf 13423693290526) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14645746213) (lf 7471066642406440) (lf 14645746213) (lf 14645746213)) (node (lf 14112033289) (lf 6908249828777992) (lf 14112033289) (lf 14112033289)) (node (lf 62773995) (lf 8319477576945706) (lf 62773995) (lf 62773995))) (node (node (lf 21242381) (lf 30107562080) (lf 21242381) (lf 21242381)) (node (lf 12868113) (lf 13767280726062) (lf 12868113) (lf 12868113)) (node (lf 7825252091006094) (lf 12117457523724) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64085) (lf 17618542037052) (lf 64085) (lf 64085))) (node (node (lf 8140303) (lf 14038133151760) (lf 8140303) (lf 8140303)) (node (lf 8668436843023510) (lf 15420574711884) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108183) (lf 8385994272825358) (lf 108183) (lf 108183)) (lf 203023))) (node (node (node (lf 18094597) (lf 215409) (lf 18094597) (lf 18094597)) (node (lf 31321313959) (lf 7048440515153950) (lf 31321313959) (lf 31321313959)) (node (lf 17071677) (lf 16246165788732) (lf 17071677) (lf 17071677)) (node (lf 8530729332999330) (lf 8317002870458404) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 9434640309819908) (lf 22591369256) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 89647) (lf 14178792283176) (lf 89647) (lf 89647)) (node (lf 31325522569) (lf 8175711867140104) (lf 31325522569) (lf 31325522569)) (node (lf 31871310509) (lf 8175717235849264) (lf 31871310509) (lf 31871310509))) (node (node (lf 47000211) (lf 7891764060893200) (lf 47000211) (lf 47000211)) (node (lf 12186746441872) (lf 7191380249055286) (lf 12186746441872) (lf 12186746441872)) (node (lf 21273105) (lf 34405900300) (lf 21273105) (lf 21273105)) (node (lf 130811) (lf 17623911290942) (lf 130811) (lf 130811))) (node (node (lf 25461273) (lf 7188490004479000) (lf 25461273) (lf 25461273)) (node (lf 8739115545) (lf 8952252160589908) (lf 8739115545) (lf 8739115545)) (node (lf 56994505) (lf 6625951826855956) (lf 56994505) (lf 56994505)) (lf 203051))) (node (node (node (lf 39654023) (lf 210303) (lf 39654023) (lf 39654023)) (node (lf 8175442375035016) (lf 7893277768440862) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 13288409755824) (lf 5780013451320328) (lf 13288409755824) (lf 13288409755824)) (node (lf 62245541) (lf 8174891259944998) (lf 62245541) (lf 62245541))) (node (node (lf 23526186631) (lf 26218133550) (lf 23526186631) (lf 23526186631)) (node (lf 14914706959) (lf 8948810818018348) (lf 14914706959) (lf 14914706959)) (node (lf 54367883) (lf 11289062546444) (lf 54367883) (lf 54367883)) (node (lf 34288291535) (lf 17623370747952) (lf 34288291535) (lf 34288291535))) (node (node (lf 48050839) (lf 6766963657297936) (lf 48050839) (lf 48050839)) (node (lf 26133) (lf 7895343916161088) (lf 26133) (lf 26133)) (node (lf 14390073069712) (lf 34409052172) (lf 14390073069712) (lf 14390073069712)) (node (lf 9024756340350174) (lf 8390129521055848) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 15691170269858) (lf 7048714587756568) (lf 15691170269858) (lf 15691170269858)) (node (lf 65896107) (lf 28362950668) (lf 65896107) (lf 65896107)) (node (lf 108235) (lf 7331288541329428) (lf 108235) (lf 108235)) (lf 200005))) (node (node (node (lf 4758337233296296964) (lf 17476662393872) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8200149547) (lf 14040011151390) (lf 8200149547) (lf 8200149547)) (node (lf 30791801541) (lf 17614233421832) (lf 30791801541) (lf 30791801541)) (node (lf 31773225) (lf 6486041923969066) (lf 31773225) (lf 31773225))) (node (node (lf 7259959083474566) (lf 26894725192) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25681546895) (lf 14041891248172) (lf 25681546895) (lf 25681546895)) (node (lf 16245767640260) (lf 12116652214284) (lf 16245767640260) (lf 16245767640260)) (node (lf 28627505) (lf 8316455798995000) (lf 28627505) (lf 28627505))) (node (node (lf 29173822101) (lf 11976547785744) (lf 29173822101) (lf 29173822101)) (node (lf 25684176563) (lf 7895344989902920) (lf 25684176563) (lf 25684176563)) (node (lf 14872050501780) (lf 6203738553337870) (lf 14872050501780) (lf 14872050501780)) (lf 206083)) (node (node (lf 8104385361822854) (lf 7261195211407384) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 97855) (lf 15971277393940) (lf 97855) (lf 97855)) (node (lf 113357) (lf 6626366291203108) (lf 113357) (lf 113357)) (lf 211285)))) (node (node (node (node (lf 83595) (lf 207203) (lf 83595) (lf 83595)) (node (lf 7663276553) (lf 14588961663000) (lf 7663276553) (lf 7663276553)) (node (lf 34276212383) (lf 34415137834) (lf 34276212383) (lf 34276212383)) (node (lf 124645) (lf 17616925126692) (lf 124645) (lf 124645))) (node (node (lf 11278859) (lf 13770109259806) (lf 11278859) (lf 11278859)) (node (lf 31856089771) (lf 7893828866436136) (lf 31856089771) (lf 31856089771)) (node (lf 5912387943877872648) (lf 17615844040712) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65920747) (lf 6486180168229936) (lf 65920747) (lf 65920747))) (node (node (lf 10884489737) (lf 17484854656096) (lf 10884489737) (lf 10884489737)) (node (lf 5478632320136138768) (lf 14179598638126) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 107089) (lf 15965762901004) (lf 107089) (lf 107089)) (node (lf 33353271) (lf 17620152655932) (lf 33353271) (lf 33353271))) (node (node (lf 29838093454) (lf 14587888969744) (lf 29838093454) (lf 29838093454)) (node (lf 14970393) (lf 17482160599116) (lf 14970393) (lf 14970393)) (node (lf 126615) (lf 8316175283941390) (lf 126615) (lf 126615)) (lf 217375))) (node (node (node (lf 39129733) (lf 203659) (lf 39129733) (lf 39129733)) (node (lf 24874666633) (lf 11566109970462) (lf 24874666633) (lf 24874666633)) (node (lf 17070649) (lf 34415151172) (lf 17070649) (lf 17070649)) (node (lf 27576901) (lf 8388196248887332) (lf 27576901) (lf 27576901))) (node (node (lf 10615529999) (lf 23128240172) (lf 10615529999) (lf 10615529999)) (node (lf 14911036971) (lf 15415742873640) (lf 14911036971) (lf 14911036971)) (node (lf 8177645701663940) (lf 7331836686534664) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 31871047852) (lf 17617733581872) (lf 31871047852) (lf 31871047852))) (node (node (lf 40184467) (lf 6062589015505936) (lf 40184467) (lf 40184467)) (node (lf 91699) (lf 14043233425462) (lf 91699) (lf 91699)) (node (lf 25469457) (lf 13081412923404) (lf 25469457) (lf 25469457)) (node (lf 13378667731269692) (lf 17620154753092) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 22051) (lf 10878109891608) (lf 22051) (lf 22051)) (node (lf 24878338713) (lf 17484844953696) (lf 24878338713) (lf 24878338713)) (node (lf 56988313) (lf 17615041877012) (lf 56988313) (lf 56988313)) (lf 201009))) (node (node (node (lf 43851399) (lf 219519) (lf 43851399) (lf 43851399)) (node (lf 10488109895271434) (lf 12528182651934) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 35395) (lf 7328125834763272) (lf 35395) (lf 35395)) (node (lf 27577895) (lf 8175441015762982) (lf 27577895) (lf 27577895))) (node (node (lf 27829019279) (lf 13770118172736) (lf 27829019279) (lf 27829019279)) (node (lf 32124526251) (lf 8949360573836332) (lf 32124526251) (lf 32124526251)) (node (lf 10891856397) (lf 13075775757324) (lf 10891856397) (lf 10891856397)) (node (lf 17486886587598) (lf 6627330242932786) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 48049799) (lf 7892863572529168) (lf 48049799) (lf 48049799)) (node (lf 29205) (lf 14182013508672) (lf 29205) (lf 29205)) (node (lf 43603) (lf 16244131530764) (lf 43603) (lf 43603)) (lf 8989227831901374)) (node (node (lf 7394316839) (lf 6767377047903256) (lf 7394316839) (lf 7394316839)) (node (lf 33603806378) (lf 28368203788) (lf 33603806378) (lf 33603806378)) (node (lf 113245) (lf 6203878945082404) (lf 113245) (lf 113245)) (lf 213321))) (node (node (node (lf 27017941639) (lf 13423691717656) (lf 27017941639) (lf 27017941639)) (node (lf 6051088909) (lf 7895889108576286) (lf 6051088909) (lf 6051088909)) (node (lf 8036632260609156) (lf 6696456399899656) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 31333388969) (lf 17615852953642) (lf 31333388969) (lf 31333388969))) (node (node (lf 4464141) (lf 27431596108) (lf 4464141) (lf 4464141)) (node (lf 8386960926004390) (lf 8951009841290284) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 106063) (lf 13491046991884) (lf 106063) (lf 106063)) (node (lf 25303559741488) (lf 8177092699136056) (lf 25303559741488) (lf 25303559741488))) (node (node (lf 14868143221908) (lf 12526304652304) (lf 14868143221908) (lf 14868143221908)) (node (lf 25684176551) (lf 14183087250504) (lf 25684176551) (lf 25684176551)) (node (lf 61011) (lf 7329638468569102) (lf 61011) (lf 61011)) (lf 198921)) (node (node (lf 6587436581) (lf 13214573166616) (lf 6587436581) (lf 6587436581)) (node (lf 8740691487) (lf 14523474927652) (lf 8740691487) (lf 8740691487)) (node (lf 48671) (lf 17615046071332) (lf 48671) (lf 48671)) (lf 221525))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2cca67ec43ab6638ede64c83863478d22349999264683ba7d583aa65f801a13898a227b85ea27198fd0eed98e3b799320e1854265a98a21ad86a61b2995265098c602283b630f8ca632c9ec2662997e27b86f21bb84d2271990265d84161609529099ccc6342400b40e99427ee8ede64c848266283ba0028546643400b099848266284526408cbe7d0903a65083fa6469fa67d786863da8ee63d683ce0028e0e6638c760f24e0f0ee903a65085561a999690eed03a6508ee209984820ee99891b7ceea3d743bb0e183ba32c997e32b998e3b7993262889ee27191750f2dfb63498f7630c8ef241042673b799320999faa6464267139848266284526408cbe7d0903a65083fa3b799320e1826666499160ee8c7232b8cb2663997e1488d2222f8e0e65a8c321e7903665d8ee61b78f5a0f2591740e99423b8c08a1ab98c5099dfce13984526409f4240e99420fe838635184e217a85e662f997602986de0f18f5a3b98ee264583ba014809202298a265f98c604e88be0998011645c4826628ede64599317f3c4e63b799320e1801a0ee9fcb6288cae149998d7d0d03a6508ede7d09f361149fbb1a799517d0c56e3b799320e1869e65484521209902162858666498be35181461388546662990e64c4a2723180c22898cd6247503b3b799320e19f42631808a40e83ba3298cae64399897d4df526465fb734984c140edf4263183fa3b783867ed991a7ee995211484827e999027cd998a1b49f5e32f9ec23da8f6e3138c5a3828e723b98eea3d6903a31e83ce07b800a62f8c3234a8d26664998e15587ba17e8dc23aa99957f1c6b665a5fc335c9fbf34c8d362ee5fbb1ad87e665a5f5f3b79f5e64c5fa77e999197edc546663854265a8ede64c86b665484827eccdee6625faf0af87297d0df4264687a27eb5f433b799327d09fab13c98a17d0dfaa1b49fb21af9952120998a12c8ede1149f3664c99160e183ba00780520248696628997e3169f4226d89c6360998d7eccede64c86be6548482662990e1559faf1b299697eadfaa1af99517eac4b27e9c3fa3b7993211484826409f366628cbe0f28f5a3b98f6a7d7d8a27d2c13e13c84bd3b7cede7d799527d286be6315fa33d69f9f4268f697e0c44e0e185b27e783b230d8c3a7e05f9f005801a0fb8c4a1385f9b0e183b97e5df6a3c45f93230809232c88f97e3ceaa3b55f8b230809232c88fd7e1c38632983ad7dad0963d95f4b3b783860229f4a6638cae0ee5f4b6288ede0e19f6a7d299197e0c3ee00a84e17dac50e354808a3b79f5e65483860ee8ca632c998a65f89c639589ee57a49fb2c8872927bc9fa2e789ed3b7c386153854a14e998e65a98a26469f6a3b7997e32c83b611c86b66545f7f35a816a416d05a7ded0163c75f772db9f732fa8ae97dbcf1a7d8d07e3ec4edf628806e153998e271853a646813e1399f623b799297d8d98e628813e349837e7d85f6b04f8d260df84e6014809265f9f67271816a3c48ede7d8cf661325f5f11c83867d5997e7d783ae02298c66288052007801a22f838630e8c3e31c8ca632b998a66389c62b688e23ea8fb23b78eea3d590323c69f62646813e14381697d8c4e215b85be16e85b266498be6408d2232e80a60de8c320f58e0e1b486966505f5f11c9f5b0e183a97d5c3860248cb20ec5f4f41f8f497d2df4e63186ae1b29f497d4c7a265a5f4f02283aa11c99521ad869e7d2d96a1e8994145dd17664583b97d1cde26645f4304f992a7cfcede3d984bd64acf1205a591732b990f37b998d63fd8a218398be09682024b54d872f68b6a3074d7f35f8c3a36141ef0df80a616583cd07ac1ea00a81ed63cd33a38b934d51bc0a232f83cd3f1d6a61d6941115dc57663c990e160991515dcfc663f857663d4fc7164857264a4f3b0538bb93becb162c48ef70528bb9346cd1a51b8cee5374b0742390923bd8efa3f18f3a24f8b060b55f3b41d8fc57cdd90264c85726465f333008b762a98c1d7cbc1aa0cf4d1b33c8cea51f4d173468c363455f2b3008ac22da8b417c9c4160ff98e17c8c2920c55f1f3008a862688a2d7bdcc067bd5f1b1779f15252c9662528b417c5cd463715f137c48df637c9e097c4dd5237a9d5539dc7be264ce7639c8c6d261c9922c68985350c38632c83b934fcd4234f8bb97c3cb7e0c05f0b2df83057c1d0a63fc5f0326b8a397bfcc0a2d08e962ee4fe73be8fe57becc0624389a22a08a2d7bdc90e28d5ef339b8eb57bbcc022a68bde3064dcf1e0947d372d8f6648841e64d4d4b3738c4a372430b1388d4a3538bb90bdc30a2c882f57bac2b20d25ee717d83f57b8c11a2625edf3778dd67905ed77b59eda542835a4d05edb0d883724a65ed753596d20d79309599d66653596d20d593f9599ded6542835251253df4f7875a1cf96654f7d3fa1cd93dd7b5c36e0d8937d7b4d9926638dda64c5ecf3188c3a7b2c08a0ee5ec70df859e1305ec309b86957afc3760e759ff67f806a017989d67fd9fe01598d9) (ReplayFast.packedGroup 6 0x5498e265485f532fa9f51369cda6803500342c90022c3600f3908e4a31b5f733029fde20f8b3e3ac4fa72b09f713e8cfa63e8600b8008ec9801d0ba3f8d0763f8600330388520d05fff2d79ffb33a8e597fdcb5229c8c157fccaca2ee5fef3348d0d7f1cac27f15feb30388220d04f4b2b08f497f9cbde2a88c1d7f8c6c670946e31b88f8f4228f8d428d0a64288e7d650d94242b5fdf302883e0d05fdb39a8e6631b5fd73028e6e2148ebd7f4c1ba28b4aeb2b08ae97f3cbee2a289a227a5fcb3278d752b8cac22b8502b40b90297f1c28a2ba58c734b98c504cc9122d0412f04b801604c5fbb33199773278d0d20bcc0e20b99757cbc2b67cb5fb7067833d7eccd3a1385fab4069fa742c90ad7d9cbfa38f87fa3a25f5f30383421ed82b20ae86957d4c28a0c65f472fe8e3e2048e897cdc28609f804d664d0a642849432508ff33fc998f4298fbd3fdd08a3fd597f21099770ae8341650d0b23e64f570a98341361cc02361439f01e839d338c0ea3d590963bf4cdf3388cde2d0591b3518dc1410ce6e3938eb13c7c38a33890411c2c38a1e1870a2d08ce23c759033278d09631cc9e35e58bf1398d75628c6d21e1517745d800f00399525e9c00a1ae98dd5e8cc5a35d552b327905f3348466342503b34a85a205084c540dc5c633484660eb4fb302e8b413d9c14216584c53d2cbda2ba4f1f03283ed383c292275cbea0c7494b0519f65238c48e19d400f0039035154c8be27188e1003c9d61bc99021bb99761be86f6003839254a87a26468592650855266398a200298de0dd997664085927ed8f763e5905e3dc90163c78f6e41f8fb23d28f664258d2622897a25e9806a04f903a0e7840a66286ce38398c665f9f36230808e2528ca207d88fa26d8161154c8a200298de0dd8552628806a62f84be3dc90163c79f467cd59437ea98a1275c00a63789d6663994214b85027d45943275998e00298de325800e0dd98a201a9f5e65a87a2228991a349813e65084c9275c9d66648d830e48e161a549d7664800e0e4800a63797a25e98d8226d89d665f98a2326807a62f9fa67eac00a63784fe14a9f517e9c39200298de0dd816a3c68f1241f90963d28f660e783fa7d7869665a8c4e1e8879a646997612f856e16483ea64058bf04d813e04e991a62f853e34e9f6716e84e1360c00e360855240d5f5f00286c66375f4707d81597d0cc9e35c5f3f0ea8f417cdc00a637837619e86720fe848e15b998a12f8c823db9f4e0e75ed32e7831d7b1c39230f8695360d9920e4869630f8c5a360599300298de09b86ce63159433db907e3d2839e0fe8785645c40a640505722585ce19d4f7b244804d382c8be2b688dd003d93200298de00383fe64083fa1bc839210b998a33483f203180ca00b97a25e9869630f8e122d0878e2df8d11003d9320e4800a63783763de86f27b1856e7b4991a13a99427cd83f211b952a6629f3e38299163d090963d99032415800e050999217d98bd645c00a63783766455f3f00298de13a856e0e483767b09f42631999201c85f60e798be3d081427cf5f3700298de3138cda33499926628c827d0594302f994262f5ed364c8f7a7b185de6649ed2378998a240cc9e11b89017b1c6f20e49ec67cd83e60fd846e3369f466625f430e4800a637837613a857e34a84c23db907e3d2839e01c9ec26315f371bc9ecb0e4802e1a55ec71bc839231383f602f98be650991a1e89035650c00a6378c960dd857a13a814212f8f6e41f8f4a645400f34a8cba00358ff34a9ec53ded9326408f7a7cd85821ea99753ded93200298de0dd8f7a4258f4263f952a645c39e01a98a1643c13a080815963fc00a63785166284f7b640993200298de63f800a6378376643991a1e88f79643cf663d584c212f8c2e00183cd63fc51213a9f51415c37613a84bd40ed03a64090563ea8f4212c800a637806a5e897a663f998e15785663498c8e7af83fa100840a654998a22886aa1b38e0e65098c665f8ca21e187961bd86fa0bb894a2d08cce34458ff00298de32586c67af996a0ff855264c503b3d0800a637806a40e994254a9ebe0fe86ba1b1995265a86f21f7878554ac00a32598dd45dd03a650504303283f140ec00a1aa98dd40dc00a6378f7b1b19969003c4c60038c313c5d09a3c54f6b080863d0eeccc60ee4f5f3d590963de863d3bcccae35d4eeb21987893b9c8be3248ada23849e70e19ec9275c9e62758bb90edc38632983b53b7ccae348c3860ed49033348d090f2c8c224043bb3aa8dc10ebc0be0fb43830e183ad002c38200243ab4258f550e0c37a64083aa11499520e099420df991a1e89fc50eac37e64683860ea8cae15183ad0eac3ba348400b3b799320e1800a0ea84e67f283ad0eac00a0e183aa32b83ae0ed8556022996a1b298c50eac00a3b8997e0e1998e0ea8d220ee991a0f283b601498a204f9f650f2d98e3b783ca64c4ee30e1809232c83b5383cc8622f806e27188e238b8d69348d98e3b799320e183ae)) (q (ReplayFast.packedGroup 6 0x35781566a952930d79376388938149ae18e864929249a8e2249d52930d5929e3889291864ce264d1618f49c929a0d59341862ce127b0618700684e1860c14215e84bd85fc4d21ee617b2fb831d85dc4da31b617338a8e265a2616f38a8e2651046e338f86e242d5f9f7e78f7d85ac11a1df82ae7c261677da84c542bd0ae40661630068121857cb4a272615b3648e913cfc1460134ef32878ab529dcd3a3bc4a0f3cf8a0d29aca6a29d95c9340c8ca2ee4cff33f8d0231b615734b8c6d854ce6e1ed614f17d8dc5852df6e23661472fb8bb93d4cfb63d44daf2de9005368cdae3688c6d84eccaa23e5093071833d401cbe2813493f4058fc24018e5a24f82961cca139403d00e42461430a2a03584fce6e3af613b034830584dc90e28a61330ab830584bc5ea7c5612b2c78b3e0be61272429ee5848cbc22d18a5e234a08d815c1b20135fcf2fb9fce26881cf23f8caa27c41c307081ce0134c1702f8c1533dccf6815611f2fb8321386c2a66639f2e7cd468f1a38e19846ccb20f261170a9833d844cb9a0c6610f2cf8305842cfe240961070a98305840c7860c160ff0aaa0817ddc2a67dd60fb34b8d7983dc8ce2b860f33f890ba3a460ef01f8315250c8d22f389422b760eb3859ec1801ca028018e85839c1d20cf60e32f8831d837c0aa04860cb3988e3683260db214a0d739b8eb12b4cad22348ffa7a34f3f3f88f3d04cc0ba04c60d33648e8d833ce623a160cb3638e85269c9a631b60c72e28e85306cb6a30660c338d8e8582fc07e04860bb39b8bb941fd07e2ee4a2334f8a2226c60531d4a05182dc90e28b4ffb02188f53f4cbe27cc49cb2348ade2728fd23fe608f8238add3fccbce2348ff22b760b32808dfa82bcfe641e4fcf24d8fce27260ab2f88315829c2b201360a338d8e622ff609f3568dfd826cb220cf60972688a29824cbe2307608f7c1901e2fc60372fa831509cc2b209c500b33683f5004c0124025fb73938eb17ebcca223e5f4b3748a017c9c3e27eb4d430248d417b9c99a280546f2e28e7d429c08e23e509b364880e3a450970f6871d422c9d22ee50873638a0141fc9aa013507701f80862b94c1b2f68c19418ca4a35689ca2808fd63f24b072d88b050c2c38e0c2505338fa03540fc6ca7ed439f326839d3d9c37a3d94553322855140cc4127c9502f108946d3a2c37e7d243c70de83c5305c38a7b943cf0de83cd0f5c37a0f544c70df84c512fc37e12f44cb0df84c9130c37e13044cf0df84cd236c8be23648df22f88dd281cbf62814bf32fc8c152ffcbfa3a2433b2ff83393a3cbfa3a34e872fe8e85283cbf62834a032fd8a01282cbf6282500f40b900d3c1d07e3c14faf4268fad3e4d09a3e44f474268f453f4d0763f450074229005405d08a4214b934298b913e5cf9641850133e590513edcf963ed4f334058f313c2d0163c24c334258c313c9d0963c94c3340c8c31402d03e30c4b934048b912c3d00a2c350074018b0d403d00e2c3608b32f83d30de83d17fdcbf27fd4e932fe8e917f9cc027f94ee701d8ee540ec37e40e494b0e389490ebc38a0eb5f2f3039f2d7c6ccda7c65ef33029ef17c0cc067c048f323088f123fc8c223f4e1b2b28e1909ccace09c43b30e183b10fcc38a0fc43f70e283f5309cc023094c1f3008c1d306cc0230643ef0e283ed0fac38a0fa43e70e283e52bccac22bc4ae72b08ae52bbcac22bb49b323289b123dc8c223d48fb23088f928bcc0628b491f231891d138c38e1384a333018a3128acc0628a4a373018a3528ecc0628e4ebf3028ebd3abcc0a3ab4eb73028eb5637c00a63746970e486957b0c3927b0433f303833d3accc0a3ac4ebb3028eb9650cb766506087210a02140dc38a40d5f8314e9f817bbcb767bb5eeb3039ee9820c04e7cd82a20be607f2f88c233008b76308607b09d83150d2cc0e0d260771fba02981ccbee0c5606f00b829181ac9a227c55c706d884a0d1cc0e0d143433028341570d5c238995c5819cc4e34243430ae885a0d060632fa828e0c542ff2cf82fd7edc6be1b39c29663cc0e7ed594330099413f3d98e3f3605f3298d0d816c3be7344ff33fc893506ac19e06a804d650cbde2a68c1d42cd9422224fc34228fc142bd0b22fe90ae3a25fd3303890e2a49fd1815c74e814ce3a3964adf2af8add813cc02308604b242893d3bbce06421908a41b401300490163bb50433029041811c44a63b60430bd82fa0ab87853cddf3a3cd60333968d8e80c908d80fcc022de8c213f5d0b23f5603b3318dbd7ecc38e7ec603720386e927bc8e627b6033380907341d90713d5c8523028f5580bcc0e3d5602b3038341809dcae1128dc91bac3be1ba602330382ba0d247232688bb91c7c71e2cf8721807c28a0ab8b720bf601b2e887b5410c846410601728781e9041c1127c240f304180f201360131f8831d65fcc0e65f5f77303833e7cb819e0919f360be5f472b09f75549ce627d14f8b42c8f89224cbe230382a62de834230888920c75523) (ReplayFast.packedGroup 6 0x2dd8a8e30763974e0835a49d63932c68c1d8e3cd8e2928dfd8e2ca96826e09a3074adf2f38add8e1e3860d6836249b63874de837249341af19481ae03d825188fc8ce8c95f137c4a23d7fecb527fe4a232e78a21250cb4a2504ff32d28ff18becd3a8be457313c8571426ce3e42663830ac833d867c4ea86760532d9a0517f7cbe27f762f32f0a2f188eccc6640622b336a229885cd4688e439f020a2150ddc3760e7455301b85518dfce123168c4e3718e163af637b0a99fe98ddcd8e87a8e8d2ffce362ff61e328d8a32246a1e18dcd02641c8e058dbca4e2428a018dacbba288c14a28850632668bd64186367230a1f18d8c6621fa8561097c25e09481162aa635b8d686b61b19c358d7c66215a635b77b86ba714635720688b18d4c8c28d3e3368d2e3428cbe32e49063473148c42342634338a8e26489633f3178c4235da31f2fba31d8cec7e2209a1518cdcbea2b96333230a3268cc924238a92258ccc8c28c98e268cbce2e488632b230a3272da8bda2b863231faa1798c7c8c223289f57a6de967658dda7a6630b11d83b140cd8f68c290326f5842a641631b23088c62df89898c5e1d67c263130e5a22614ba22d8c1ce4e8c14ae72dc8ae58c3da4e6a284f668c630b63d9936704840672b63070ab8b418c0c35644562ff0d790d98bec53e35e62f720788b5272cff23fb8fd627262f32d18bf1827ca6e82762ef18b8d5e37f62630518d4689846e72d98e3a0a6a0521d490823e286e58bac35e49762e746a91ae31b62e3334844e32983b200583ed8b7d6d653683564ff62db0e4838e1ef502f0de902d610cc4a13857cf61084fe5f362d71bfa2d333483e98b3cca612180820ec62cb03aa2c73c28f4d8b0cc4a35e62bf27195c92eacbaa85f482b20a88ad8aec36252d62b75b5835e536563f363963d8acccda0fa616734a859a85962af02f83e5049c07e04962ab02c83ed8a9c0b20f962a333483ed8a7c1fa02780e58a6c9222aa61ab86a81598a5df7a0566287028a2858a4ccda0fb628f02883d18a2cd2a131628733083cd8a0ccbe0f35253494947a4d6836a49e52538a083560d792518a0d39a0d392bd7e7c14215e9f9e18f627f33683ad89ec0be07c627705185da138627301b88da7db815d89bc05e7af626b34e853e252614f34b8cda287a14d899c06a7af5f9f7e784c5898c5ea138457304f8572131483720da1c1897cb7a7f9625b3668e8d895c3560d893f15baca662958a725ba625334b8d71893c2462ae624b2d48a4e2fc50bf2f28bf12bdd0ba42f8fe240a8a022bd8bf1891cd8e4218e3e83c62436949c0614c9d7125bc086328896e23e623f7809d4e37b9dfd4d8cd3a32b854635e525b496835e4d8623b16f84e12b9c28a2b9621b2488d0563dd8f610b841611198c963de21a10e840a63d621b88698cd88ddc1a14a9a6d88cc07e04a622788ca22668d850267d6227143a22588cdaa671484fe746622f88b850614a9bf988bda4213e9a0988ac5de0fa622714c9bed888c7761e3621f7069a121499c91886c4226ef621711d9f59884ccae0e04c173368c15883cbda2daa04d882ca7e2999265881cbc62fc483f20f81a9880cbc62998bf187fcbc62978bf1074c1d2071804d87ec38a0e184a187dcc3a37161f32fa8ae187bca3e09861bb2faa1b987acb8a28061e72e887b9878c9ae01343272fa828e0c961df4058e5906ae1ce06a60eb1eea0ea1ec5fdb32784a106ac1aa0d14eb706881ae0134eb32a78261369dfda3ac8da63ad61db1f888b5875cb222ce8989874cc827af9f3e0f361cf0aca0293d4cf5223647771dd87e20c461cb3c2904d871ca1e2ac60a72668a097d2c2b68295087298899a2429085272ca622669f4a27261c306d834586fcbde86f5fdf2a58c257dccec27dca04e2c89fdd403d00e3965f732e89f7186fcaa23094a0f26c8bb90ceca0e0ce61bb1f8831986dd38286cc36a4a761af2e8831d86adf4e3c661a73598e7d865e19686aa1a673c852a68b61ab13a85161449a35869c4fa13f9a51865e19670199ee1419be5865e19667a851e6fb61a313a851a1449d19867c4fa1409d71865c4f213b99f50b0c26a0b0606f005a06d864cd9279c534b51495120d39349863c01a00e82917f8c08e0f2494f25c894e2d04ccb3338cca2d05dd38639fe2774618f1a986aa71650af42b8bf14ecd3da52e834e4bd52934eca18d2b7c8d22b7526b0d3932d2f4cbd22f597211ddc7821f887760c78ba22f8929280687ba7b0826e3168292006926a196864e138526b1e087e20c78be24a4926a22d52932089292864a196866ce2e5de61978658e2e51561970d58e2e545619350f97660d595014a4ce2a4a48e265da529338994420d5950549ac7e20c78be23b187821f887762098e6e85487ba7b0826e3848c3e31682923ac8ebe006807e02288aa3b0831e2fb8d7215a84e217a82520d1926a4a493b34ec937e0d794494ecc36a0d395094a4d2920da834e389950d4a4d29251393b250787d6))) (q (q (ReplayFast.packedGroup 6 0x55865630229f597f3ca8a7f3655f09482622a481f18efc64a8ef655b094826205c8a3e281655724d9405954c4128a1654f0e4838e1ec4f375a28f368fa654b24d96b53cdcf365a28e2685093fd951cca2342604b2428a4224e5d2f2139ef11bac29e20286e9403ccaa2b84f375a2835638996d64039fe62daa3e90b5c2d63cda049403d68a38983565b582c674b96b52d9cb661d48e3a40365430d593e9941cc4a35d64b71f8a17973bcd528c3850e1499ced3ecc0c23ec64a33b188b133dcb5e33d63bf1348559133c5a213341cf07389e98e4c62218e92f1849caa23615fc717286697ceca42849568b0d48362389968a7ce944d5a2ce260d4835a5a29fc68e48e2a4cf63935a2835a0d48e267f1a392897a16d8e4c35a0d49fc638a97257f1cb6a2f6a3927f192758e4cbda2da9fe67f19425825cbde2a1a39282561df2a18c1d5c2caa636148ef23ba3253f9c48e3454a1b3028e4e0aba13e2868b413f0ccea2d790163f08b027ff4f9f3f98f9d5a2c3625a2493724da4a294fa4b68fa968b1d7a4a22f889368eca3be8778e2a24da4a22de8be23078a3e902a54218a8d62389970a9419689950ce26581650738e8b5e94163bf24da4a28efa53f0a2a0a98efce2a9288be27cca541877c75e0d6a4a22f889362dea14238a8c1e8778a9694f61df8ef89369288dae92d8eca8508e2a3938846948a13e3628e265c28b5e87763bf24da4a22de8be230782ae8ef9f3238aa5430d6a53f389933d94ae52a2ee653b234968194dc7e60c86533393884684f652f32a88f1946c7e60c464eb1f18889869cbd61f4a1a5928c9367cee14292c493792d893693a508f1b78f1924de4a20ca9d2e389a396389a4a23f494162988cea2d79d2e2f8875e85b8b6a942a5128c99436233890a24d8fc27ce8fde42381827b99ffe4f28d8a38e93e239ba519949e526222652b39ba4121ee89b335389b1949c60e094605333aa051948cbe290261df581974a5c28d6233a8a628774f4b2da8f493dec8c63de64a30d49d2f8389d2e3f4832a928651f0559add74be51e1f9832a74ba4a3389a3e574bce6e26d8d7e5708d622f88c028fa8e268c98ac28188d865aa9f9223e8bba9288a9633a9c8630e9ad213f89b20539d2d947e50a8fa61df266a1dd83dcf163c04fc33f0a0f624d651b39388563af651733a8e05944ca96361650f023a139942ceca8834f3b3ce8309941ccea39665033278d0593fc8061fd969593ed02e0288ce193dc8061ff965593cce4a3af561f1ff87f658764eb93a8e2651364ef3b6904193ac35292d8e265b560a733a8a623804183292818282961df37ea0b241b8b0287764e72c8a365938c3f62458cda28e646f30da46d394cc523198e528f749af23289ae7cd64df30d9fe1936cc46315838a0e18d0612764d714f8d7d934c0aa07761bb0a2a1b991dc77691d64b7804a4b5933c96225784ae846c09284664cb23d808e0c446e70ef86e592cce2692c64c730e8c4a34264c30228d2192fc97a34564bb022a44192dce26912a4b338a976992bc5166a964ab1f8a491929c91a2d040c70f983ea0318cdd928dfae8c9649f2298311926cd6218b815669964970e1838e156649322e88ae2098ec5923c8ba22b88323b15faf2579fad922ccb227960132f8a011921cc9e91b9901920ce6e1ee647f4b2834e4e94a172858bb991eccaa91e8d7234c8bb991eccaa34d8d7191dc65a22e647334e8d7191bcc4a35c646b022829120ac64620a646739e9eb1918cbe2917c7ea0c7645b02a811d7edcec220c9fb5915c54e35f4b172c58bb9914cc3e3168d71913c99a2918d9a2bd8e91912c7e22756447291a205910ccae7e66057069a0557d1c4d61ee4af32fa9f462bc643f2fa8bb990ec34e4d146c31b09c8190dc7ea0c4635f1faa35d27ecb1e27e643320988b190bc826835642b06e833d909c1ba0d1642332a9fe1907cbea902641b28c8a3a2438ab9905c39a71464133028e6e3ce87b9903c2760c44af37e48af1902c7e60c752b333a8cee4ac6407365a0a682b8dfd900ca6e365a0a682ba09d829cd968294eef005801a0774e5b3bb8e598ffc63218a95218fec2820a3804d8fdc9c676063f3705a19e73e63ef2138e6e85f63eb3898e2a5b363e753693fe0d3930d85fc7e685f63e34fb834e53263df2318ac62d04a0f00e8ace28363db3588dfd8f5cc463158d0687e63d36408c9e8b063cf17285c23af60ff2c8a0fd025c48225780958f2ddfa78589c66a442ff2c782fd779c2aa0335d63342a1d5221dd6221f888675e5d63757888277c5d4b752887e21d88867585d4b8f29d4a2209de58f2c87a21b9d458d1dbaa2b69df98c6c1128d1a3198f1cca20f2521b0a2921a4879f358f0c3620dc929d8efcb7e8cd828a25882f94ccca6e2998a4a4cc603338da0318eec2ae04391371df830544cd13244d804d8edc2aa03f82f98ecc28a0c563af0a28fa58eac84a80a63a72a4a0b58e8ce4e39086958e7cd5a33a8a62266890a82c639b) (ReplayFast.packedGroup 6 0x304a25e35f9b2a66c8252143810e8a9893e1669b0d2e0d68a49f493f56895a64b3893e4ea95aa388959e8498b814b3c93e4ea95a65648b834b383660d395c22e0948924fd5a62f88b7a813893e5708eca5a28f56522493f24f8ec256b5edf8679ede78c8dd278d619f78e9e4637a9e4d6fbdbee868a19e73c5bef7019c5213d9bed8a8ddf27168402734559b24d963540fd03e5665dbf5938e265945c1f1b19c1d708ddbe1a786ba7085dbf70a86aa76f628f11e9f85896df4601362470168c7a24b8ada237a58a33e5f3f017a28e7cf9ebd3cec7a63ce556f11c956d88bc54a0e7470b03187061c262273638a5a398a09e4198e873f59fa67b98b023a161df2f7a1dd834c82222c6093119a2a1801ce628344af7366899a2bda2597dccb2e2cf83468da8ebd032c0ca0fb533f2dea0914ced33e38993396e4c84280b5b670aa80fe7c2558f3aa85fa35248ff32888fd55dc9ba24a88d935ec4e635e556f1528381556cd2613255430cf886145cc5468b3516f0b983112fed16e1b18bf945bd16e1b286ae708516f6d986a66db4bfb1b386aa6e44aff889a22e14d850a67a433b018a2c603a4333050903a0638f323dc432f0f38006131419f801939e06792c20d98bf9067e31a55fa0064e7832e552835251f8fd28ba955a55b8332559819e290899a24290867ce8a065638d9605c95362178345067e31a55fa0064e7832e5528fd20d4947e7cb8be245c916e0c5a23209d831e1f18332559955a3f68fea7c18fa22b795760a3a3fa06a819e1d687ee94943338c6957e801939e0cb954a0d4947e3f49f2e2a89fe681c8b2288c833e09881b619aa31a948957d0cbc7e285ea31a55f95660cb95420ce947e0cc95890cecfd2556a2ea7dc883655b958e54d880e89143338c6957e0cb95423f4955a38b9576944a5de55b958e204a2450cbe31a55f8fd25568a6220b947e5628e2e55da512977956e5638e6236390862bf8fe20cb833242e83398c6e0064e7836e2fed54a1f8958a2758bf9801d58a8508bfb38b95752e4df0697b4aff363890a2fe899a421a0063f68afe2e48bd656262eb2a5a389758e3864d9a2ea4fd4f7b65c892e78b489b3788dee7ae42a30448b7e1988eb2850a60298487828de87de0a888b62078252226a55e00580c20aa8f7a921a572262489b006a35d0a8c2a21f7a612226a01a90242a31f7a6121e0877a85081121988eb22dfa31a8ed82fa0a8869630f8c4e7588ee20f2a3be006a3618c6c112198a142980a6121e0a31a1de8eb22df9ec230f8c4e3429fe2262891298360f3292a0f1937c98a3b890313c7c3f29378f1d971c81e971661304486620988aa697e660f198825290d87ea0a1a35e820660b0a1a4358d8c1128dea55d3c7cf1e0fc8cd2262635f051a5ad3dec1122df82fa198a35e8d8827e094a5fe0518f79981d4823569471980c6620e1838e1fa8559758c11275862c78b1837597fcee23488ca626265fb1f7a49197dc0b20fd5d7f3b785627d6597b65e88a27885ca71879ca565edd7e735841610483fe799997a719a5f302083b597be07a2b765ab027805607e80e9890cc7e40b88da3eb8f593a0e24296a4b837dc95ae2e0a20e3a0a0123b265eb0c18b2e2cd8bb9979cc0e34065e30a18311977cec2883601f1dea01d976ccda1988666885802a0fb65d70198159974c42e89965cf02985860f364af7009c321059bc1890e5ce890851292b62439739a6614aa241973c52e14c851a69465ab973a5aa67b853689065ab148a5a9973dc16682851e71465cb219875e4f765c719187de22b615b200a159970c8663cd65bf3938ebd96ec68a1bc804e0e884a18e2c1ba8e28b9e28b8b3a0cf65b71de81053abce6e3ab623f0158c76271a22324b88d912fc14212f470f1c38c156e7c5469105b6b02e80c22d082ee1e2559b6e786c66da55970d995c1564d5aa5658bd63568e225678d8628f8a962a9959a564890a2668b5e33aa23e3f34d4f35384e12e0ce2a567493f56995aa3988bfa2de8e36888959e3618a3e96d99422a195925668cea363a0ca24290b68018b8224f65b7304959624d8892522622338895a9391e2221e2468f391868d2b7cb4a2b763b72dfa3b524fcb5e24f4ad32488ad164ac06e64a5f5f9539f5d96cc84e84f65af1588ede15665ab14999f5969c04a0098291961c26e91a637732989e56c9c79a1ca59c3134864a1584e933988e7d3a3d9c20889b252e3cace2b286951b0c6c278f49ef2a789ed0cece8e3a48b8e2c28b020ce5efb3a48b028dd53cf7be85d696147431da87424f365a32c8872d967e1428fa4d032b18d01966c50673f574b38a9749965ccd637165936ff9c921439a111c8cc061c8658f78f8e7a7a9658b3eb9049961c9a22a0a1357fccc6e2649ff13aece4e20c8eb9960d98a71d840673660f3363a0f27b9644f2f1a44d95fc99a956657b0a282f5843cb1e8436577205962195cccaa0f2656f1da87664e343e32349439033c3e2033656b26aa3f9959c936)) (q (ReplayFast.packedGroup 6 0x5d697165dc9516266890a2b7831e1f181ad052e3ae0be830609d814a34f83de5d697165dc890a2d28bce2728add0f7c3de38b97050f7cd5a1cc860e06895025d187ce0f78fea3f58fa2419888a37f87f6362a5325a143df0609f3a5918d8a194a5321e141af3fb8ffe3f58fa2281833622241a32f58ade8578ff62e290aa1f38e7d052cf36253413336b8ec28508601049c0b204940fb052813203e8dae3b0a59e4c2862e18995c28fb9625052c13203e8dae3b08b7a2f8933e0528a168978fd24cf8a9628f81a25ac96de5a996be3568bd6266890a85096ca2d288d23f38de241841a33cd94ca53194da530899a2428d5a2f58e2a2d78cea5338fce233a335052d1d68508e2a47141331d2814a31183860e38c6204ca25e35c855e4618e2645f413305280fa18e862243890d25a28132433414b3d580fa052863a1d281a22e092dd068c63a18881a28fb968a4a041a3188863a8fb92ed052cc122de8be236b80fa1d2933e2858e66948814a8ff810e06b825206883de8204e67902862224f4a17302a02e7dd8e9e340474b18a80f90f7c2860c5414b460968a44a4133217a02d03ecdae2de8be204ca0aa0b680fa2318ac62329efd03ed33e36ba0aa04c874a04380fa0b982da94f8ec22f88602522814a0d08f1d052cc0a0528b8e82e414b302814a3a78bba612869e611414b80a8f1d04ccbe28ec907e1d2933e36b8ec22de8c1205281320f78a968ee86022448dca2858d3f5ce8aaf38b9721285ca165a6975a5c597721cd87f6266890a9568fda3fa9f063e88ade1b28889285c7ce38b97465c19686266890a1cd87f69568f9e22249133728e2638a89365c945ff4a189364c043df5228dae3b086020528f1d0b8da66087993904cc14a4cf8fd22a383de0b8813200d804207841331d2814a3f4933e2a383de0b88d3e41f8be204c82aa30281e2285803e0c58e6a39982de33fa4ce8c541332de874a3f4933e2a3814a41f8dae2f883de0b88e6e04c43df289948904ccd3e30281ea285802a04c89120f78ea63a885fe26c9efd285cef6078414b41f874a36b8ec22de8be24cf8c0a80b82a60cf83160d0885e3a98e9e0c1a3de2858fd22a38d3e6da8bba05281e5285c2a60cfa3d67dd8d3e2858aad41fc74a36b8ec22de8be24cf8c0a2a6a25e8f593aa80b82a60cf83160d08ea63a783060a1827e0a2a3de34f9b6a41f53ab36ba25e3b0a0aa0a2948a1808f1f0d68dcb253951636cce2e540494f389887738a95051d2c87636b8ec2302894e2de87860c182a60aa8b3a2cba0420a2827e0a186021d2948a36c994297f8f1e37298ce1ae9921372c3062ce82a636ca5fe4eaa4860878dca67b843269353ab0c18b3a0a9a316937a572372c35a087a6066994db33458db11d2c6021e18fd20948d161d2a32e067959e4ea8dc9567c38a3ad80c54eac756754842272852cf7db8169289c20a07f9891253cb7a36b8ec221da0420a1894e9489f59254c92e89c494f36b8ec22de8876810828a2538d160d08a2625497fe5e48d3e613843a3468f360674a272de8dae3b08876810828a253834218092ce0948a2694c52cf345948a36ccdb2698821e64d4db30d68d19253cdae3b08b7a21da0420a28fd252286024cf82ae3938c0a34f894e0d0835a36c9a6267b989210e819e3cece265204db32de8952244933e30283422a38fd22f881fe0b881e2052a0b934fd7b65649791254cc0a8c1487794f8be20c58dae3b0860221d8d3e0b8933e92f82da0b9833e254875e6939d5207f8d1a3cd9489254cec2180a4be06787567548cf25c18e2e5c5474b1808f3685c8d1a1d29d5121dcb7a4cf89628cd89523f48d3e0b88dae3b08be20c582da0b98c0a180948a36c8b423a981fe69388766954db307f97b534fd33e36ba4be3b08b7a2f880aa0918d3e25489622a3a3360c582da0b98f56078814a7bf984e6128e5618087560674d3f02a81260c54a13271a271247c50e6f942ff30da5050b8e53e3028dae28482e26cb8db236e8ea20bf98b266c8252564485738a9339180e3ea5b78e2e5b242ff5f5933e2de82fe2d082da82a42ff25480b624742e32848d8a36b8ec22de8be20b8a532850a59e2159b1a36282fe0b786010bfcd8a0bf48571d2887685c88566c842e334fa1420ab82a636b8ec23ce95165b782e25a64f3b0ab82a68508dae3b08e2e5b2968654082e31cd835a6c698f20b8825134fcb7a36b8ec22f88602284460762c821e66c4603302884e39ba532181860234082fe0e284de7cd83de02ca101284cbe2284831d286ce2638a9649284c7c65f58dae4cf8be22de8c0a39b87e62ee83163ce8a1a4b39b2e3aa8a121f0a37e7b04a1b30282ae393884694c8a1a2d08d3e96542ff213860684f82fe84a846a1e152cf6c787e639b8be230297d62ee8d024cf8b7a3048f3a6c492ce0c599b20a282864ea80fa62c9593087948b4ce8e2a63c40fb09f82860b9811a03ea4da01389ae26a8aad4ead7d60319f5a6c39aee16684fe24f52cf) (ReplayFast.packedGroup 6 0x2c04b674278fbe4558a5624e90f64398ec6009804a010803694c9132458875338e87522d950e74278fbe4558a56317893a3148d8a36f8b9245091622be876a2d94fbf24ea32a2c0d14e38891612beca462f18afa2c08bf28429ee5359c36e43d493b24e8bd33178c428c78e6a35d4b9339b8c0a2328ac6851493b8d4909e439893a48c91160d5836e45691da208a02a2c8a3668cb493b44591fe2668be29488fd2490a32a46091ee2f49222359890a2908b622348b928578fbe24e50e7439a01246150e744f91164398366476518744f9116439836a48c513f439913e456a3320d7923144fc04200da1164eb81e5443d22a38892492bdd23a4808af64924b672d58bca2fc902240588c27fe8e2244f8b6645350cb0db837243250c3430910d2d9cb6e87c429b0a68b65451dc926b784fe74d51270db911d442c36e449510706da115436d106436485b216a021441c36a4414aff8c48afd437d0de7079c21437c6b670850c30d990dd427d21246188c28c9909e44290c2470836e482509f484920e230a33642750c34849186430920a230a3368d9910a2c883567fa9145461d09e48350c348388c28c9909f3889205420c48697c500367c9a321409a893f8c5c60eb4fbb31e892e01d493b0b28939367c90a23490612e1c9c66ab4b5f34a8d9d2c3c06e05a4a6b2fd890a2af88d24008b0e3ee8fe229a4a4f0a9a42920fd192293919520dc90a2948d8e87aa0c106ac402754414b05295ba06a997e52741ab43081aa4ee414b43093ba052949e06ac3560d495c2584893649f414b20d960e5848e3a0528b5e43093ba0a6918a461883e57083664b8a2ea57e8bf6242909e4209fa64008abe2e196067d9a062586885206a509f43093ba814961120fc836804960d20dd0c24ee918a461836e0da95c24b88836586883e818909d20dc83656a8e3e203883656aa4b6208834657b81ba91395f949fe4b657b50c3850909f5818e2a5844fcb1dea1313e8c08e7eb4f672428a421888d968298e9382b9ee53a1dfa63f58d8e2969ef9224c5d619c414b4b499423d98c1222495c23a1835a03e8be28e6863a05295f257f94a284593ae05c893e9009619052d94222495c23a18be28e6814a65f8e91052d5c218e80fa3a493ae05295ba4d795b13a4c35a5239491052ce3e57087fa2f88c1224fa15a4308fa21cd81493a1c892570994203e8be23f4a39a4b592e64b692e22f587ce273ca4a3568e623a48d8e3a1909d224e37a27388923f4927d224d9428de89ce5248be28e68891273d9423048be23f4a1ba8e689ce22495ee57a8e2257849cf4b589364b748933048fca52589ce584889224d949d525c0fa3049616224893652849cf39889cd3f2cc1257d889224d9495273cbd63568a6e2668d8e8898e8608a8fca273548f18e835a527a22652553af0a9a3a94b4d5d63d995da94f8e225744f6756593ae80495c24b49596804959e57295d63cd8f66523559f565a0125708c125768d5a5e4959e523a2ea5738a4a5ff893e36586225ed8dfe4198fd67e99ee62c0a0ce0d1885257757ff565959e52395c65e457d7217a1c1567d5964eba012567579356593ae80495c24b4c3664b4559756597915edca4a05c81b6901893d5e4d3ba56fce264ed5597804959556dc5d61748345565cfd256592e238992dd4d7d5b688995bd3fad68a4d74a6b81280d23fa4a5f29a92d629792d15d0c13a2cc4c2f0188c2d5cadcbe10b9ca15c1c2620948a1e07c564b17ca2b156bc07e0a455a702388f5568c2ee0b78b41567c35257054cb2f88c2507bc59602981ee0618f323d854c3172a291382c92e0188d62890407701d8e0950ac0a232f84220f444671199fed4eac0ee3c08fae35888d94a0c48a0b98795471c0828c2517f021a13944ac05626f8c2d438ccfa87280ed434c9be4c4507f5d0907e388972941fc86641fa50a5cd507f0dba14250a4fff82f83153f3cfce2b74fef7d28b411cac77a39387293fac90a95f4fdb8928d9a4068fd67e9a0c68db4fcf3fb8fd67ce4f9f200a44d3d9dfe686f8b228024ef736b8ea703e8ec92bdcbc62918af53a8e0fe0c14e6b2fba409399e1e60c74e178e8a42d34fd2a654c835e0da946280b938930bcc7e8884b8339b88521ee4b3308781590cbccc234a859a0cb4a170ea9f6a07b8c2e3d949572cc8b1a2ce8b2633284922558d0d281ca066f484229604a070e5843a96049cb66a9eb624b9e91253c06267f49130faa2b293c47f77959d1e1669cd11d2c85e0768ebe2ed8a3a2ce8349178cb8e7b08e162ee43df07085e287341af02f85da0f941330aaa0e503ec0fa04ca1425228f563c741a3349813e05a9f9613141830e4838e1f0414b93a831d03ec0fa4cf8c12092a25e845a1422448b7a36b8ec28508be24cf8a3e03e8132093a25e3f48a96092a1160528d3e0ab81821cc82f609d873659d96865a68d5a06841830ab8b3e183831609d81ae38b95025d197065a187f61f3888a3e68fd60609f3a5918d8a96c41af)))) (q (q (q (ReplayFast.packedGroup 6 0x183978e1ae8bb22eb8ac22c98b2a2cb893e19d91da28f91be10e840660c981240da3ce17285c234597d20cf8a3a609895e082833660a933a4a692a24a38ad680c51bf0178b2e47d8f423d383aa3c28cba5f4833e027820a49e91be4ab51f701c84e632551db5e3805e01c84e616a91da325cc967af51db60b8bae2c98f423d383aa3c28cba5f48a2e02782124ae8a5203a4cbb15b85d6171983a8a198112a9c21e5ec493f5ec81f65e3893e0928aa62a897d204e8cba10e8d1660c4cbb01780721398ac28a58f4e7af837631c88f260a493f2e68b1230745ab5e38b262c4843a10198326048d16334893d01ccb262c491f647f920201c83fa16a978e10e840660c98123458cd219e8aa624fe54626045ab01c83fa48091fe47d867a2e68b120938c1d01cc6ba60785aa01780725e392065f745ab47f91f61ae981e2b085aa19e848a5e395925ec45ab48381f61ae981e47d91fe60f9202482983232e8c123258b2e57095227af848a11786523d3978e604893e3c280a27cf80ea1b487f224c982660b824a47697d216a9839483d2025ec8b1214c98367f98d7d482cb9a1238d167cc8679481cac22b382e656b4cbb32f8cba604983a1179fc5480d1fe3b6983d47fd1f647ec6ba60788a21b1982147dd81647d85165ec51f70528ac247bce2e38996012b1caca2b18c9e85551eb34b8dc5479cb9a0c551e3027820e03a51db174889e3aa9541472cb9a0c741cf2eb8ac22e681ce23d51c302985a60f14b172c48b1546fc35203951af3d88f3206351a713b9aa5468d1a24699a2e1429a51469c5361439cf1468da6673e850675c519f73ba30e13c9d11465dcee7555193464851614984f26fe51934649a0a13a9a41464c4f614699e941fd07e5ae518f30d8c3a370518b2b0a43d461d18629b8a664c551874c48a7e5bb49bb26e9ac279f89c27a351832eb8a2945ede061ad9e3d26ec9ba7a989be6b749bb26e89c66b3507f41f973d458c146077503f40f91621af86ba6db50df4379c2145ac02e00e81dd437c6a643751631ad903d453c92284e44c334a859a130514303b8a7a039512f34a859a8a19fa213147af1eb8bb9439c05608980e9435c4624394af718e86224ba48df23791ae469a32a388919d237d1a22378af6435918d43fc27684850d7010836e0d890fe293912d2bdcaf644b91a223083568d390fd2bdc8de2bd8041237d1a243588de0da835e43fa37a44b48df46890d60dc918d168c92e2374333168833105fc62605f4f5301e8f5144fc0568a7513b208a1d91cac2ae1ca51331f8a0d1449cc8a55d511f195a5d9445c5169744a771518a75443cd2e7f2494f034894d01dcc9201d4d4f11ba2d5288cbae28849b305389b12d8c14e353449717683ae312a2750b5cb620b5417f05fa401025c4960254ad326d8ad12f3cbce857510b1d7a56d43dc77a22b468f39c868d0f2cbee2fa83c93d4cc9a3d48375439c0b2530509f7ac9c9210e99a517dc08e0a4442717da27d104c39a6349c321089bc1103c40e104a026110843e641441310398fa728844672f440f10384261048416655442710399221089d51103c40e107841a64d41ab10981aa92b840e1079c11109d09e5ca842610d9cad427dbc26ef84426f541ab0ff840a06a4fdb3038bba2cba0293efe20a49b8a6e5074e5f05183452abce262ab4c5f676869e6754c53323a26d310cf263c44b7330fa0652bdc8229094a47200a0051d2cdba1d2404b7a79ea63749ea9010c042009e3521f880260128e0e0c4493b388933920fc93647e404324e883e01091e2474a32a38891c9010c0425a2893920fc93a0108f360d8a2fd010c04220f893a3899239010c0428ca80260128be27c840430108c0e0a98a462dc8b7a2bd4b7329180420a9883e303893a65f8e522dc921e3889239291cf56010483f010883e24ea3429399fe920fc04224e909e3ef8a4620f91e638d91e22f2a3662c88b6e46f8fda8ea918d2bdd97e394483f29188c28cd883e212a1c2432483f291a3662db8b223ef8bea230a336442a5e6397893a2d5909e38d91262f28af620fa07642b4af73f68f9e47aa40a8cf4a473ef8c124278c5e3198c523108a469798e5e43d90e6445910e8b988022f48af5445c93a38d909e445911e443919d447cf9e2f491f5445ce2224e50e7439893943dcfbe4928e2624e4a473ef90f624e909e38d911629191e23e7910e46b4a47427893a2d59116911901a7e98a462c8a076828511724e8bee4808e2247d510f212a1c280b90c9291cfbe29190f74438939291cbee3ef893a29190e74728e224784a4724e8e362ef8ba22d5909e439922647d8e62291a4463e790ae407919e1fb999285fa1a645e50e724e997e3038e520a9836e388911d3efcc12359e0022cf8eda8364b032c09fd52d9e0da2c0cb3e80047533599139010cb0243d8b664278fbe4558a5624e8b56009804a01080364588bca2fc901a7e9a0ca45a90421d491312c0c93a2308b012d9c93a2308b662c0e336) (ReplayFast.packedGroup 6 0x1c97fa7e282ce258a11a4728bae2e689f21558d410b3c0725fe91ca0b3981e5e3805a60583ce32984820e59f863b8a4c201497b2139855660a97de08898362718ee60f4cfb63c8816d0f3c0725fe91ca016981660c83ce60c80725fe978e2c98b12350982a262892e11ba4ba0f497dd11bd82a5ec805a6058bae2e6983627d85268af43d35e380725fe82ce6078d4260a892e01698161118ac22b68fba55495d23ea877611483aa5a79812184902d0f3c55637b98350b3c0725fe87320b386be5f743c72b28ace2ca8b2e6c986950e5c4820ed42cf2b08ace2cb8b1202282cb0c18291016c3965e380725fe82ca1139812028847a60c805a0fe97b2015854e60d854a2ec8aca2b08ace1ef821e1a586d28228f5a3d88fae3c2a23e03a982a2489f890b2c0725fe805a1528bb22b28ace0b282ce1a586ee1ee42cf01c97fa016854a60886a660642cb01c97fa016854e60d854a60897b20e5978e6078e7a0b2821e4b1866221f954d0b2c0725fe981e0e5978e106844a60498323348ca6342405b0e580725fe805a0b283fa113847211e9812607983231e8e56922983232f978e028982a018892e33e904641383aa3c283d21cf80ed0b2c07295897f9016c0725fe8b9a016981e0b29832329956e0c842cb5f780725fe805a60784727d5982a2b683962cb8b120be8b262c48396339898a5e3982a24b8ac20b29409016c3965e397de01680725fe8ac22cb8b121cc82ce0c083c60fe844e11e981260c80a232f8c7a395a24660a9f8a24890e10f1c3965e382ce01c97fa2ec8bae2b08b262ca9f5660a8ada4e5841a112981260ca2e240d85ca8f3983a28e9446363942d0e5c0725fe839e01c97fa0e5981e15286b6608439701c97fa0e780725fe83962e6854a0c843970208ac22b382e60a441cf32fa5cd058c08695c40731ae981e01c920647940e7248812d01cc07260b978e03997d2084809e01781ce24881628b291f5058c16201c839660586ba607848e16a41cf0e598161ae981e3f98161039c07260b81620e598165e3805e40d981210180a247d8f4e3c283c607d80e603a82ca248892a5f7982a02381cd0f1d78e0588396605903660484060f1805e47d8f420ea8cba1ae88e260743c70e591fa60540730e598161ae981e058848e5e3805e2ec80720929036415981210191f63d083aa32e867622887b901cc39660586ba607807222a983d01cd78e058839660586ba607848e01c86760f191bd01cd78e5f481620e598161ae981e123807207d864a5ec813a0f38406604a2d21bc86aa60643cf5e3805e01c84e686a91f50f1d78e10198120e598161ae981e058848e0f38bb22ca86768f38ed660f416360c81622a9978d058d78e017843a47d8f4e3c29f7a0e598160f3807213986ba60783c660b846e60e816203a809e02897d2604845e3368fe1058c9225ec855e26d816204e97d20928ef1157d78e24b982a2488ac256991e511bc6ba607978e0178396605843a47d8f4e3c283c660b8f420ea846e4768dd260d446f0f1982e03a809e02897d2604983e0928cba11788aa19d43c724c80ea02780a25f49812117842637798390e5c39660b83c637998390f1c39660b83c637d98310f1d78e0e5982e08f805e10a91f63d38f0a2b08cc60f18ac60e2802260480a203a892224a88fe60a43c71838cb50e5d78e017842a47d8f463df8f4e3c28f420ea860e0e58922483983211b97d2027820e03983c62b598110f1c2c601c84e61ae981e16183c618f86d23ba446f5e3839611b8922017842a47d8f4e7de83ce01c84e62878ab62aa81f626d816e5ec446f5e3860e0e5920e60c892224f98390e5d78e017842a47d8f4e3c2860e01c86ba607839647897d25ec855e08880ea0289812484890260c43cf5e385f660583ce11b98324839209484d81601c8396157a14e3789839483c0720e591da157520b17d978e017981610a91f63d38f0a7de807213997b2088920303a91ff001815911bd816017842a47d8f4e3c28f420ea86ba6078bb247f91e25f4920260e858a604846e33480be0fc86fe1bc87c1480c42a01791f63d38f0a47897d21ae981e4809812028823603a520311b842547fc922605893e60e8cc69408cb701c83961574ad71ae981e11b8d1524fc05e10a91f63d083aa1ae981e162981211b8cd265d8dda60d458b162a5510f3c05e10a91f63d39f7a3d083aa01c84e62eb8ac22e6982e08f8df660c893e248892a60a8ca223c89b627c97b2940816232d8cd23318006604983a16283cd24fc6ba607823e017842a47d8f4e3c291e203a97d2028981211b8cd2109990260e8dd660d45f75e3805e01c86ba6078ad624f83fa1238642197845e47d98326048f4e0288f0a17d982e24c90e65ec45f760f805e47d8f4e3c28ac22b391fe60d920224b982a5ec821e03982c60b285f65f752032ec8bae2e680ea374820a60e97d2287958e3f681e947fd7b2476821e03a51db2b0892224b982a277a52d2b5cb9a2c488aa813493f)) (q (ReplayFast.packedGroup 6 0x184c61234140f309c82a666380f11d1d4561d19699428d4f624294dd41ae20e4ce4dfb37ea0b241a8b8a4284d9b3588d5a0524afb3668afa3e7539f2b0900e7f0539758d967a0ef95614abcd5a4ab53937ef8d754e2c75a4df535f3638fcd4d6c8d278b52e7200880652b51b31cd875654f48df46c88de01352e35a595860ef96554b7c802188909a1cd90b1032cb4233780c94b6c09e0ce52d72428a423fc4873788887277c51fb138801a0ec474b217834a873804247e434b217874a07683494b4ccc687d82654b2c4ee75e52c72149ef14aee0da214834b2cf83491f0c8521f052b71cd93d94acc63a18c92bd4abca6637f52ab1e291954a9e0022c89fe5282cdfe419906a3f5999251b8a094a8cd62052528f9068ab11b9ccee1b952873779d6d49fdd9224b993d49ed7223899725492c85239b8c0e2f89f7280a52433578d6255a523b48e92427138536681524314b85326a8523b6b49c8614a9e412f6cbda2da8612369522b48a9762365965d48acd9258f49b326c8bb9489cb6a4038da5488cd968e747232f787212fec3920e18bf9487d972716843a79252136ab9e521439d1d483c7d6905520b1439959481db861ab9d3d400d10a1d687564e74ed73b59d1240084fe70d51f744293dd340c0423018d01469d1a677286ba70951a71a786aa70f519f8aba2a609448cb46791f513bc4ee747851e69144ef13c84ee6ab48c723188ca28a8041145dbee14591a613b85226fe51a7705850a6f945176fba1a214ba3f1144c51688d85121479a11145daae716851675e51a3468920648284f2469520b4819d1a1479a41481c52214984f668d51fb0708345247d19224751f76de9b7614999cd467d19e13c850e6e2519f67484f66775197467919513ac4ea1459a453badc1a73f84fe69b491f3ba91f614c891d47dd9ee1409a2d476da1270684f26ff51c3149984946fd1be1ae86be6dc51bf6ea86ce70f512f1169f85438c0827d6508f13c99e1420c99a2f3451b420851a149988d420d8e614598a5415c60e08f820e3a35047183a21e14685166b74fe720588ad3d2c8263428266392a13d309ccd28aa8c251cac8321ca4c270ab9f0a34548232eca5bd205c646198865a1838816208881a2098f4a494a1ba39a8c264a992aa4b2933a4ad92be4268b462999faa8814c2730994620d79531309d25286e8c2651e9466521947651c8a7e2d1a2067ea9099309c35e30995865588d920d7909a42e907282795813d2c816208889e198865a067a20e2158f3a51d834e36b93953cece2a0674c230719f01208c822205c816198865a39a8c223f94ebb38b9339308cc22391ce260674c2355a94820d78936067481730888a62058662196a1ce80b997e360853e14ea35a0c7a3222f88e463ae8d5a560836a4e84ebb558836a4e44e474ad8d5a4b14d831ec8d821ee4dcf806831d34fc59212f9fa24704d1b29f8a664ad4c274aa835e54f4c2320587ea22c481722a8c268838c222288646198865a36b8e463468d3e205997e41148172058dce38b997e51d4dcf65f948134fd53654e8e2254b4d1b86b9fb5309cc222258646198865a34f8c26067878e80b8dce346927a20292a9373d47a202953d346c35e3ce4c271de997e4944c23198865a373877a308882e4944c23196866219188aa2258dce1de882e883819e3468eba7ed8ba23088c26286a0163d24d1b346819d411e47e5214dcf225865a373a02e1e34dcf19690463d8935a3ce8dcd411c65a1e3819e22a8dae411835e24d8e6a558504719686623f9c19e38992c53d8c2c61e34d1b3468f624e2834e4a94d1b494a07e3458d1a7994f63494a20e3d8933a38892c53d8d2520d381764e99b52864a0165324f4b3459e666d492b205d8d193d1ceca30942fb0a982f93bcce6e1f04eeb4649c1673e84fe6994d0f7588d0e3ba836a0d394d13badd620d98d0d3b9cee63ba9bf214399f93bac5321409a393b9dab671884fe7484ed7400850e14c9be936fe4121384da78c990a63d24d0f7588d0e0db83524a54d0f4c183564a14cbb214a15132dc5ea02a8a1e0918b3131ecc8a01b88d92ccc1460794ae3320843a7af4ad7028840603a4ac730da2c1166c42216689f12adc13e10184fe44b4aa75728d5e5bd49f3015a4f924fcca611e8d0d240dace087999523fc0423718da636f48e31168425155ccae15589e51a9c5da09446133288ae117dcb562d1977116aca7e4bf457f0aba5b503cc0f20be455f3898e2e5a1449f32b9fd9105d7f22b69879073c416073446f105908e07344431618f5d0f3c49e06a95210f1df7a2cc43a701c82cf8a58f7101cc57e8a2405b01c97fa0b3908201c97fa0b3808201698162eb8aca2b08ace2e698320f3982a5ec83a6481847e5f78ede2b6983627d89c655784161ab981260686f21a543a70f180725fe98326078e56016981611097b20f3982a2eb8b9a32b983627d852627195660e995e90f1c0725fe91ca0b3981e0208d2211583c61a798190f3cac2) (ReplayFast.packedGroup 6 0x7479e52139813e159955a7e48f7278b9f7a2718b0d072ce6e94a40ef1d79389019e0e201940c75769369019c06665f956e13980660ca80ee07d9f2e2d9a40a5719aae3638b9e2fa89fe06e9fd29329b4e9389e2e04e9cd257c80c601b83c231040ef55b955e03b884a07684d27ba8d8103bc4be55b84e607284c22bd9d7a0f882c603b9df21cd875e5a340ef0fe848a11c848e11799727169e4a73480a20178ae23d38f0a03b914224895650f8c3e24f144c312f93065ab966258895de1899e3e13096da364909a42e907282796d5130d2c687192b9072c6760729d7912fd56e20b913244e865a8de878d0f8c75a4ad420f2d28a69075c9c226f9535066e5620c440d789a9b4d031d67a94e9671019d87655b84e603581f66ab80c675e819a15b84d2670a3be7478cae04f8e8a3dc9f7a0568052019805601b9bb265c9e2e429a42225a83ca4e7419b0319d7a035819a0759d7a06683e224d820e59343e34f596ad0ccca1e84b420f1889541075d4ae18894d1066dd7a55b9aae07da43622d831e209881a2fa8d8e91d919e7349396066958678f9c5a15a8a920ffa52e55c935a55540c7035956e6ab8662031824a0c7a51a78f8bea06694ea3cd972d066c9be2709e2e9089e51031c0d655b864a19887f2031819a4108d8e075831e2e78bea8e9a4ca78b83e20d496ae5b188d25a841d77d4831e3cd8b9e8e995c9066d56e19286621fc80c6197878677c91b255040c71fb864a197866218394ae534947a0319042544819a4de876e2228f9a7e98a46543419b85080ff53f8e2e54340c751e94ae61c987621894ba0ef9cd259280c62c78ead035d56e035a3ee03f9d7a0668d0e07281d60839e220cc877e21c9541083dd7a072956e1349d1e139820e6d385fa17b9e5673484c23db86de1628de6203420f75e81ca56e821a083880d075d29618e94d1072c1ca18e863655141cb4ac9305066c0fe8bd80d503fd56e03584d2747856e55789fe139864634380fe788a54e879819a07281d617585c67959cd233098fe3dd8f962d784be201954112fd1567cd8321066d56e03fa17e2ed84d21ec9e221918642747a3ee15b955e27f84e66d3a41a05084be1728db63db8f7273486de3cc80a606683321b48d3e0f58cbe7928d160ab987261d890e2df8b4234286fa329a2a10cce4fe5b6881259840ff55b84d2747955e27f84e617385d21709b4e795a41a7348bb6029a2da0cc8b9e557831a08289ae65c80fe55447f378887f23bb90424b9a5765b64eef58795411fcd4ae53492e61fc904252e40d703595763439f5253f8e2a7b5480f78f99720468ab9035d56e20380d675e956a56440d7196881645a9e224b89b4e3bba45a65c956a4a580d64de52e30cd95e64a5516b209881a76f934a4ec8d920ef9e565929cd1203d56e86ea4762039d7a56495ba18d95d1203d56e86ea47657d88162039b4e45a95aa554516b45aa1ba91d88b21dea2ae3609cd213592e29349aae4ee821e65c55ab20688968ab9df2734a2a24e5841a107a11a1539972792897a26e480f20395aa554caba5549e3d203de2222c83361de94ae52e880e54455ab2069dbe2259b6619b95ee0f9881656a9cd20ef94b957de42e410a33a3909ec20c455f358d962a234964157bd2f64af83e681655eb6d395e707f9aad19ec4e619e4b872e19e2d310c15a3108189554d5522989185578ca624ca55df5ab8a6e4c14d8f3529e565778d9236355df5d58d96595555f2ac9e3e4cc955d576e55650443e350783e250355d75cd89365df55cb572a4ca78b55d3959819d573c8d252a55cb5cb9766234970d56ed34256cc9364ca55ab05d9dbd569d3ea24d93f9567d27224d92654f1c78a77c53c34f089364f1559713f9aad564d4ae1899295381c60e38155878469e2e01b89c60e99e5155dd57624d9ed555dd32a0d696ad381ce0633b881555bcd7e5279e5155ad56a24d929155ad32a0d3941d559caba78f555f4ca8ab25c78a5a78f55534ca8aba5bb8a7a78f4b872e19e51550d6ae24d96d154fc3520d693a74e992714c0d3ea0d3930154dde5294b9e2d54cd4c635694d9527d49e4a897310e9cd7e139936232b9d1e894813e0e99e5554bdf9601c552335696ad528cdee792549f3578d5a579549730f97a1524d6de3cd94d9523cf364d953f34fc8e224fe548769e9c2a14c9ded403d00e4e44d8f363963951bd0e27d6808a0bd540b3578d6250950b738ba16e51549a73578d625ad48ef23b89a5414c9925024f8f42d8f8e41453bb198881622a92f64ba880e4ee546735696b14b9e4f64b995114f5c62258d53d34f488d24f5483733a8835518ca5294548373638e024198fd67e98835502e1761ee49cf2f589cd231c8c687850032199001168cc7e1685127092a1c51f0ce6e1f04ae30178ae131ec9c631e511701891252e9cc824454a232e98a214f6e1fa96e53bb0fe997907bc14207b4a070348a050f7c38e0f753a75a2924d4e8c9aa7fc4653350a3250f6c3da19484a1))) (q (q (ReplayFast.packedGroup 6 0x1b990e3c49f6a86043a775e9aae78f83a626f823201b846205b8c2a31f8f127929f6a45c83ae747445f24884be32285260f48462119820278f813e6d3845e74744c705a815e1319e52154ccae15391c5131c16a05781362489aae12f84c678f897a792855215cc4e60e7455332280663048466374813a79591266d344c713184e614391c68b39d1e30e9e4a2529b4e0f0c13a0f044c73228466375813e04e9e567479b4e14ea26105ac15e6ab806e04d89220198c127168c9a05a9d7a144846278f897a7928ba63d39f7a64384c33789b4e7958246871446301b823226f82cf852816d05adaae04d815e05a9e5271682ce13fa4d674743c308183c10b3daae04d815e05a9e520359c5a326806e2488066304846626f9e3e25e8976792a4d674784c279584626d395ea0b39039118d87261d80aa11883fa10d840a77c9cd23f885c60f98706337446334a987261d83763d083aa7da832e1319cd215b859e1188fe28ab9e221c58cdd130d1264359b4e734840a2858f420dd446701b92ce236416b716806e24884be31e85323ed8f2205b816a04f813a7479b4e117822e78f445f25e8cb6792843f3749e550e9d3624b2418f1118f0637880ea4789e560289b4e8539cd1057daae04d815e75e892265c818e08883d2794806e0e943af04f85721319cd215b857a334845a0eb9b4d0f4c06e14989c60f48c79063daae75e822201b9c5a144842a0dd833a3d380068a5415f057a45605799726ab806e04d892279489c631e8fb63c88f0e06384e61439d1e7e09cd210f9e4a108a5aa6d38dd28989e5510fcca611e83b20f8c08a0c4418f087816d057d9726ab806e04d89227168c9a0579e52035818e78f81d60f1c0d60f89e4a2b883c63d343e303580663048c9e8be9d1e0f8815a3c69f4e89b840654a9cd10f8c1f607e8ab26d38a1e40d845d063c22626fa271057dc5a65c806e2718c7a14c8f523ed921e1018f22734974240d9b4d04ddaae0579d7a04d818e78b9f923fe808625b9c5a144a142792806a2e98f4e7de990e0f89b4e78f824683743ff139a4410c2c13a07380a646b418f0639aae01b81360579d7a0198c120c2936274784ee0ff9e3e2ae81f60e943ff04f806e08c83e20f08f127929f6a0628072795430b6ab806e75e80663049c5a144830a3d39f7a6439b4e0f8a24e78f43e308c84c205b430b0dd8ba60fe83fe7929cd23279fed063c18e78f9aae79489c60579d7a149806e04d80663048aba07d816e3c69f621548dda795830a528818b33181890c2daae75e9e52149856a38b8149063de520578df275e418b121a05d04dc18a78b876e65c815e75e818a78b9f92716842a14488c20f89aae015822261c9876794856a3148f4e7de990e0569b4e04d813e7478312932838e0238bea0a08eb60c2418b6ab815e75e9972119818a7949e3e01582220198c122aa89fe10f936274784ee04f815a3c49f6a3c980727958a1e6d3809e15e818d10fc8ce6ab99720159d7a0889c5a144842a3269ebe3d39f7a3c2815a001813e03a9d1e3de8d3a7d09e49062de3e01582220198c1214989c605b8f1a3c49f623c18f2630b8dda7929e562aa89fe2879b4e027813a062818e15b85861639cd27888d4e77c843e0d5913d119c3e2057a1ed0f8c15e65c806630483e25599d7a6ab82221199e2e7e4a52e32a85122fa90a694d8a5d162ca66162446724a90d10f8daae65c806617b9e510f0c9260f0415f0579aae0198c121199e3e5ba84c20f88a7e794858a03582420c4a45601f9c5a84e9e2e326a2722499e4a1248c9e7ee895628d44670938ab90f8c15e6ab863601989c229f858a0909b4e04e896e78b8c8a29ca2710f0c9be31fa2710c9cc762718951057d9726ab806630483c21199e4a0579e3e2ae824a07d83126d3809e0c9a50e78b4327915997224b997271683e20ce81d71398d7d057daae0f080d61199e4a65c815e26f81d60c99e2d057c226015815e3778f1a7959f4e7d8912a78b9f9232a9c5a83e84e62b840d704f813a0359d1d119d97201580663048c9e8be84667479cd204f80a21cd9e3e2ae8aaa09281f627f9b4e165818e3ca8f165d084e613f8ac624f9c591cdc06629999720898c9e8be9d1e04f80560578f1a7d8873678b876f94b83270c9a1391cdd97224a8c9223643c365c9aae0198c1279485ee07d83c278f8aaa09289fe0c49b4e1cd876e2719e2e275a4c91dbde4a04e99720278056019815e3c68f127d88f063c98c2e0629e2e0d59f92487913d1cdc06665c85ee0929b4e3048aaa27f87362718fa278b473704e997202781f601580660578f1a3c48f063c9818a0d5913e0fe8d150f0de520f0863737a9e490f0de5227080660f08a722a943c379489c201985ee07d805613983c205b853a3c69c5a7d39f62323a266445840678b9cd2328846517bcc122ae9e3e08989c2162ca724c444c327089be794917e78b44bf27089c678f896278b445f7958ab673443e365c9c5a4878406327846673443c3) (ReplayFast.packedGroup 4 0x10a83ae3259c59099d74283d91e1035dc5a6ab99720158caa2488266035822678f83c62578c82792426771684fe8be9d1d035daae0359c5a015815a3c68f127d38f067da8ae279282666d390362b59cd1099e2fa7479aae96a903a0fe8266795409b0579e2e04d9e52026896225b863678f416b11d8ee1026de520579e2e04d83a675e809a78f895e528409b65c9aae04d815e78b9e5205a83a675e85261179b4e0888cb202483ca846838601588c224889c205b8f1a3c18d2235083fa15890e6051809a8fe83210e9c1360579e2e6ab816a0e9843f1398d410e9c15e78b9aae04d816a65c8066304843e78f895e79283a6117c15e78b8cb20249aae015813624897423c68f0696a83fa348443f0579e2e6ab813605a8cb20249972015892208989c205b8f1a3c18d220fe844e43980a2734416b65c80562489c5a14c816a75e822210a8c520ebcf4e7de8f0a480416b716853265c80560198c1205a9e3e2579e4a2b88f4e7de97420e9db4e449843d05adc5a14c8c8e65c805608989c2375816e7958f1a7d39ebe0fe921e3288265057c1366ab815e05a80821319d7a1179e520ff8136057892205a84c66ab9d7a1179e520e9897a7928066304936274784c2)) (ReplayFast.packedGroup 3 0x62c4e644341631399f59057c97a06241373228a11035c95e7e4409b29f8589019c15e78b806602689d605840670579e2e02680d602483a675e9b9e13b9aae04d809a0579e2e03580926e79d1e04f99720e99d7a0888056248806678f895e792815a0638f19019c09a035815e78b80920e99d7a0eb806637d9e490ebc3fa3b7406765c9aae0e99d7a088815e78b80d60248056026813624880660eb8f1a3c190e60288ede1169cd10ebca6605b43a70579e2e035809a1538d41035daae65c80560579e2e02681362489c5a0359d7a1448222))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14315832778760),(3,14317711826952),(4,276136600307031751799606276),(9,100033),(16,105667),(18,9023586226511952),(22,55399466),(25,34413312060),(28,10492577332614666),(29,43505453589),(37,4204722223965350021),(38,14045654598225),(49,3681985048455712792),(50,2272956331814239162006),(51,3573301278731210887),(53,16039743163045),(57,11565311005257),(59,10878095487518),(60,1995749427243638925457),(62,66962073),(63,15421658415134),(65,13837351070865),(73,7048441743351945),(75,13766483845257),(76,27824829063),(77,3840053625231882),(82,45152300),(87,16455282543241),(88,22591899693),(90,26487376521),(95,8600558001681),(96,65633443),(98,32140284461),(102,25278107813),(103,44101672),(104,1966246616825076228),(106,8175442374248489),(107,12529940123279),(112,3500961729889246852),(114,2355966820887724915900),(115,20217631886863),(116,3735817413582200452),(117,62232621),(122,14179607584911),(123,1838984329988415503),(131,1625929723878000857622),(151,4042487289214214798),(153,664967043043676131844),(156,23932512403),(166,2183407864999603737),(168,13838564274833),(176,6414433838246534),(178,1996073896697064394884),(179,923708835994542283268),(181,491865409691184547768328),(184,8315624722817041),(189,24736245896),(190,14864787777672),(191,62246572),(194,969860914154058030605),(201,1967268540397655049),(203,5378642594998538279),(204,16454879893135),(206,665327331016819347974),(207,41757838),(208,66940575),(209,49888910),(210,34279874207),(221,20075359784997),(224,30646816933),(229,31321311876),(231,23801711241),(234,199463),(236,15691170269828),(237,31316855428),(238,9058839049895598),(240,7226434788877),(242,30659676804),(243,4185826496421120044),(244,3840053633884173),(245,10351222040579590),(246,4185791242926367368),(247,6837817086647940),(248,49367685),(249,12530342776454),(250,15829952975015),(251,15828877659782),(252,15829951401606),(253,15829952974470),(255,31852922925),(259,8175442374234153),(260,2143142813770081917481),(261,8318037968083029),(265,32122162831),(271,51726893),(272,2722049399440033980431),(281,1804118820301838858),(283,18499644968463),(293,11842745355919),(295,8354456611933320),(306,20492642702858),(307,10492584982748682),(312,16103756617354),(314,17615015926309),(315,17617463566893),(324,17617465198637),(325,8316454741559341),(326,8314800073628168),(340,31856085641),(341,31859231381),(343,28501932598),(348,23799861805),(349,3428939870916075016),(351,13838566896273),(358,1025688344169342310921),(360,11406963394220548),(362,6413467993285174),(376,7826076048385685),(381,28486713945),(383,1885032229074855034896),(384,55672896),(385,6202225919533582),(388,8213793760979656),(404,30254913701),(414,13217940185133),(419,124599),(421,32528492178),(425,6204498391147144),(432,9021518181867541),(439,203559),(440,6903987312525075478),(441,4261095317197337),(442,5588619149530911263),(450,2051487104196962504871),(451,16449637535375),(455,13081444705446),(456,17210123329229),(458,17549418646681),(464,6767926818668601),(465,6414017755120185),(466,17546997218948),(468,6874167943152158),(477,28504847017),(491,7826077127376555),(496,34272269471),(509,4620072841106716719),(517,25950509608),(520,17555465796791),(522,6803527818895021),(523,50687647),(525,4476741070131760),(527,7895344325378079),(533,28491969040),(534,34273574542),(541,14589768036894),(545,17617467301953),(548,8422282870464655),(550,17624191783473),(561,4294759441364491396),(562,8315629296704020),(567,2345876149121395522606),(568,16455271533199),(571,2236207275724573082786),(572,15696548434117),(573,14595962014340),(574,15695473642116),(575,2365496931657792978082),(576,17620139024401),(580,4602480794114019495),(583,16241463478317),(589,16265550367),(590,14587889250832),(592,1876493624525727752),(594,16104159270543),(595,26349670917),(603,31326309001),(609,15970888681608),(612,17279518606498),(617,14044571664429),(620,4511425704498927787),(622,17623916054605),(626,4620075868245515337),(627,8744171510332),(629,109244),(633,30646815381),(635,16248586211985),(636,969752721797568010761),(638,14937676148390),(640,11759150178276422),(641,4186670233060135433),(642,591312330080269110370318),(643,4511848055745124499),(646,28499833390),(648,32131618447),(649,12112894108175),(650,16383207118022),(651,14321487285390),(652,16383207117966),(653,16383207115918),(654,16383071587470),(657,26267918565935),(659,27824829073),(669,62215845),(683,28507699788),(692,4619998959326501449),(695,23376050819604),(697,29583837337),(698,29584632468),(699,29046966420),(700,28641938068),(702,4475091667943983),(703,16243074091053),(704,66968735),(705,3479087575113048270856),(709,33612214986),(716,7259960828305030),(728,27291900075),(729,67239583),(732,63820456),(736,34274890911),(737,9023443407247932),(739,55405747),(740,66951875),(746,15349994053293),(755,1948551218563944980),(756,105155),(758,16041893009608),(764,24202299093072),(766,49366676),(767,26267917808190),(773,32125832847),(774,34418830032),(775,30256771280),(776,16383070518923),(777,4203841376235900569),(779,22279223282185),(780,7011619336587609122),(788,10281332988987913),(791,12668313282572),(798,22279759104525),(814,34274895007),(818,8213862748890262),(824,5316783586016496644),(829,25854782762537),(831,4367733621030212258),(832,65648835),(835,15418974089360),(837,61182120),(838,7189176131035688),(840,30645766788),(850,34154060974),(857,34284339359),(862,16317982808109),(863,62232748),(864,13081981310098),(865,59091664),(870,45144653),(871,4405617082800713),(872,4602202692574348450),(873,15698295625928),(875,67224217),(876,14589768298526),(879,1206365692757855750936747),(882,55655454),(883,49903794),(894,591312330503306348366908),(897,6636101421901338704),(898,1967268544432590345),(899,12939701855364),(901,17626462250642),(902,6836922121267857),(913,44104232),(916,8952115276639382),(918,1118157522554390081584),(919,25546276491),(921,49903786),(922,105133),(925,4151347050875278498),(928,16243075663917),(929,28398210284561),(930,20484992816653),(931,3753197108367465481),(932,12990603201387078),(936,1995749638349062213764),(937,34553036953),(940,14114516705928),(942,28491971088),(943,17557085609150),(949,8316179056717869),(952,51728549),(953,8316591373581357),(954,9019316742676525),(956,34275419306),(957,59080857),(958,17209454042763),(962,207625),(965,201485),(967,28495610385),(969,199439),(973,25807876639),(974,44083752),(975,3500820990655270020),(977,17485003858112),(978,17554799166120),(980,2678969353654309),(981,66928281),(983,5316502733550800912),(984,24878075929),(985,4262748215345711),(986,2805059747909703048717),(994,211767),(995,6903986900071895574),(996,201533),(999,2291987043023356463),(1001,56732308),(1003,201541),(1004,8670640303840903),(1005,208709),(1006,22279221422601),(1007,7895338560037400),(1008,3887010409665827738168),(1009,7050088989888569),(1010,14869359047304),(1011,3876132708717076),(1012,59085457),(1013,211791),(1014,17209450134687),(1016,15829280312975),(1017,6803665794980392),(1018,3104046136038807576),(1019,595841864647958121852769412),(1020,1876493624525753364),(1021,215893),(1023,7754326193803910),(1024,22588457529),(1025,67224280),(1026,16448428265094),(1027,4277238524682806444),(1028,208745),(1029,215929),(1034,220001),(1035,20217631100425),(1036,8174891275718697),(1038,20493313791503),(1039,25281251476),(1040,67239607),(1041,17623904444973),(1044,2236207379970002082466),(1045,14312722932233),(1046,187149),(1047,31332590247),(1048,4405616276966468),(1050,17622422824976),(1052,217969),(1053,15147331818117),(1055,17482177903692),(1056,1948551218833166868),(1057,22969371630153),(1058,4511953608862442189),(1059,9017376325785108),(1060,27824827531),(1061,6697699689193129),(1063,4620005495206369321),(1064,7261745783541278),(1067,1173570163732780195902),(1068,13480089613266992),(1069,28494047768),(1071,24206058500176),(1072,7894720084754497),(1074,13420736856641),(1077,32124522121),(1078,6874167135748672),(1079,25281258660),(1080,23129574025),(1085,6803665794719897),(1087,10252243475017),(1089,23529861777),(1090,13216728019513),(1095,8422351589691025),(1099,31317905061),(1100,34410426527),(1101,7612422758411400),(1105,9023439911311405),(1107,16313948112969),(1112,6133853018201734),(1115,25281507977),(1117,27952979976),(1118,17620152709200),(1120,16383610035910),(1121,7895345002488392),(1122,33612737226),(1123,34154072750),(1124,16240656540205),(1125,8316179863597101),(1128,16243075666989),(1129,34408064164),(1135,34408056980),(1136,3807524119237384717),(1138,108220),(1142,9019316742674980),(1144,4758337853920645636),(1145,108180),(1146,16455824940206),(1147,28499311148),(1149,13218611277881),(1150,4223403268374352037),(1151,9432437527678468),(1153,6486180192350256),(1154,2180035238952417630728),(1155,4258023996990183977),(1156,9023442328778797),(1158,4040618732812812372),(1160,4406372191212079),(1161,8354187651160264),(1162,17482441619567),(1166,8319480007544877),(1168,14041350429224),(1170,34284607647),(1172,7892865466310696),(1174,3284190124229028888),(1178,7187524173708825),(1182,28507678796),(1183,4618594268265878064),(1184,13219016288905),(1185,4185967225699858480),(1187,4295322534408691854),(1188,15414409109624),(1192,23118010957),(1193,17553719377553),(1194,2180180980884752592941),(1195,12956453652699696),(1198,34426666638),(1201,34426707103),(1202,9020142183282733),(1204,16455281761448),(1205,3665026476184084),(1206,665327331016819351049),(1207,8736113454639),(1216,3681703160083152927),(1228,15420849431117),(1230,28491950096),(1231,59089049),(1239,4474267034227220),(1240,31863166629),(1252,8354394079863980),(1256,1107159247668910194508939),(1257,5569595494903824),(1258,264018730651642324052085764),(1259,45956761),(1264,3681069834935221784),(1267,14252499100335),(1268,1885177189232777915416),(1270,287672027661125895219044749446),(1271,13218607067193),(1276,7472301456261144),(1282,14039202945560),(1290,20217633197577),(1304,12956178501636656),(1305,7190822854384192),(1307,12667513293465),(1313,4258025376601632813),(1314,55648272),(1315,3464334109464363032),(1316,13215384008768),(1317,63822508),(1319,15420588350048),(1328,16447755603590),(1330,67224272),(1352,4042416088975458368),(1353,26267918560799),(1354,31870771879),(1355,9472230542038538),(1356,7190827280662558),(1359,10878116200991),(1379,17693037657743),(1381,9020126581249573),(1382,4042414851484572703),(1383,3680295228989517840),(1384,4439367421650088597),(1385,3681703153637539352),(1387,14588969297033),(1388,4042412789900262928),(1389,32124526239),(1391,11840183883800),(1392,25814925356),(1395,1958494941585868086302),(1396,7895340694917151),(1397,8952251086848031),(1398,3681984628616347160),(1400,4042412786540909072),(1433,15418974089336),(1442,31752735),(1473,2207562583903878844550),(1474,30254928529),(1490,14596210487886),(1513,14311925772808),(1523,17622161185317),(1525,34271477393),(1552,15897598187146),(1576,25818386487),(1583,31871060013),(1585,16455825725612),(1591,14311925762056),(1597,6203878968185385),(1600,31870799016),(1603,9432784883685892),(1605,1921456566119264700936),(1606,17486885510315),(1610,13656768323262986),(1616,59087561),(1631,93855),(1737,4438204548649929878),(1753,27026076295),(1764,48053913),(1767,31854512772),(1833,3428939582056190502),(1867,34426707119),(1874,13081981837377),(1887,6626779441744516),(1903,30110433326),(1908,34409112740),(1913,6977933679333511),(1958,4295746327951757392),(1967,10280714513697284),(1968,32528492181),(1969,30783661714),(1970,32528492167),(1971,31586339477),(1972,104124),(1973,15418974085240),(1974,10877036184129),(1975,8390129546786876),(1976,4186954117812408985),(1979,34418825929),(1981,16383207117454),(1985,213845),(1986,13837351070856),(1987,7084723748284552),(1988,8319482697179192),(1989,16454879108267),(1990,32132126375),(1991,15489719176334),(1993,8668436978553479),(1994,16935246204054),(1995,41755271),(1996,30256763537),(1997,6836921314907270),(1998,22967089928777),(2000,31871062732),(2001,17205419924107),(2002,6836922120737924),(2004,55933081),(2005,26486067365),(2006,23129574020),(2007,17212399777951),(2008,203589),(2010,199467),(2011,166669),(2014,207629),(2015,586580704477760980259844),(2016,23801450149),(2017,31317905573),(2018,28506688165),(2019,17693042376895),(2022,30646815364),(2023,978832084474884268047),(2025,211839),(2027,16039743163012),(2028,16309915047562),(2030,16455825723560),(2031,16318115461330),(2034,31871062700),(2035,7473339381654148),(2039,34418826897),(2040,15696548432533),(2041,30255717009),(2042,50675350),(2045,47270115401),(2047,25854794568248),(2048,66928278),(2051,8989020060222626),(2054,29712021682),(2055,28639063705),(2058,49888918),(2059,49888921),(2061,109204),(2062,17486886589134),(2063,34418833561),(2064,7613041099483272),(2065,4617465615406617124),(2069,3735817411837107844),(2074,16247379041997),(2075,28494080647),(2076,105108),(2078,112661),(2081,48053902),(2083,1750639676395390996),(2084,16035440316038),(2085,32002907853),(2086,15491464773262),(2091,189263),(2093,14321487286926),(2101,34426711230),(2103,7047339143139972),(2104,115388),(2106,13081981310101),(2107,57741957),(2108,4476534776958014),(2109,137993),(2113,14868144796296),(2115,33200091784),(2116,55408788),(2117,41759374),(2118,28507736741),(2119,53835924),(2121,30254930577),(2122,33191962760),(2124,14868151087752),(2125,16383207118025),(2127,34290130110),(2128,109209),(2131,16455819415183),(2132,34275424434),(2136,7047339142091398),(2137,13694354521345546),(2138,27025822361),(2139,28494066200),(2140,28501930550),(2142,105148),(2145,16103756617349),(2146,33199580821),(2147,28494080651),(2149,12942928594989),(2150,30096277589),(2154,10312046829900804),(2156,5569043063127065),(2157,5569595510407710),(2158,55935641),(2159,34418825873),(2160,25547325073),(2163,49888915),(2164,496790094862269765913604),(2165,15969947823752),(2167,30255718093),(2169,29712021674),(2172,56732356),(2173,16454885153966),(2175,24202298038857),(2176,47270113357),(2177,24202298040397),(2179,67224277),(2180,31854776485),(2181,16447756654218),(2182,31333140553),(2186,16448427479207),(2187,25413634697),(2188,7048439730082438),(2190,32140284584),(2191,11407241090701833),(2196,32140282060),(2197,7472301448931359),(2198,1182384384254850135297156),(2199,30252806801),(2200,32123213455),(2206,7259960295104138),(2208,10351427123695110),(2211,31319218341),(2212,16447352950406),(2214,15421268400201),(2221,7894514726371345),(2222,6132955089240622),(2226,5280754788997532676),(2228,16036111405223),(2230,65632419),(2231,7894514733742144),(2233,4367733418490394670),(2234,30253334161),(2235,12956453648226833),(2236,47270111824),(2240,13420730565151),(2249,59091652),(2250,59091651),(2253,55937177),(2254,66945714),(2257,9020693007084088),(2258,108739),(2261,17618139443383),(2262,16243077761132),(2265,56732355),(2266,4512023977606617231),(2268,24272498106416),(2269,31317904021),(2270,50675353),(2271,8988741414250158),(2272,41756302),(2275,12956590818499120),(2276,11976548844081),(2277,5569595510391320),(2278,30256766665),(2280,34290362002),(2281,14252096430734),(2282,45956758),(2288,10877037232705),(2289,16040145816196),(2290,9023443406199352),(2292,16317842282664),(2294,12955418828759085),(2295,16934844335766),(2296,3717732370493243409),(2297,6766277557286976),(2298,28504552000),(2301,1921998405724320063501),(2302,7507624615810182),(2306,112813),(2307,96277),(2311,109229),(2312,16315023723157),(2313,27832958609),(2314,27824827537),(2316,17626462255288),(2317,50682516),(2318,7891211620728345),(2322,109249),(2324,63822540),(2325,31863169701),(2327,57770669),(2328,59081389),(2329,9023448222584893),(2330,14590714915474),(2331,62246604),(2332,31869474987),(2334,8353981491943621),(2336,34275424426),(2339,7894587488169648),(2340,15419116187824),(2341,25279158947),(2342,16241439037969),(2343,34544640660),(2344,8952249627277496),(2345,4439367835583327367),(2346,30115459248),(2348,30120407648),(2349,105153),(2350,31854774933),(2352,30645766805),(2353,61723304),(2358,13768637633187),(2363,34284339383),(2372,30254931601),(2375,9023431566973457),(2376,115373),(2380,66968759),(2381,57760404),(2384,3681703153774919711),(2386,3681701232856039455),(2387,49903779),(2390,6023011534253102150),(2392,23129574037),(2394,3844293654932433542),(2396,16315023723140),(2398,28636689032),(2400,2143575159334322085929),(2401,14592597373077),(2403,9023445017885264),(2404,9023439911279140),(2406,4617890158425954829),(2407,25809973824),(2408,8670293209736358),(2409,28505354389),(2411,6626779844923524),(2412,34290130095),(2416,19493323295),(2417,25952345773),(2418,24467505721),(2421,9432438199556618),(2424,49361541),(2426,4511355059797308040),(2429,15829952974473),(2430,15419115135149),(2431,3898195765886259332),(2434,25949450885)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25211,get4 s25211 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25211 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8ffd0f6cffe255801600c80aa13142e30d182462b841f32f58ade2f38ff62e290aa39f418307c81823f487e20b883da3bd8eca1d083420f38c921da8fc6298851a2a582d25e9451b3bd87420d08c923f483ce1da8fc629894922f585fe1f196be24287e694c95c235f8d8a7ce8d9e4188dfa3f596ca24b9066194851a37f41f306087e22f882e20f68aa2897875a3d182561c881f118bd6e65b396aa5b0935e5ad41831f882e21cc83da060862e26887230d0874117fc76a519418306083da1f882e230489a203e85fe1c88b49213cc2a5b741830f687e221382e21cc8c023bd8eca1d0910a2e48e6e39388460609f26280918a95aa035280c76a26549ab4c3834e53649974fc93fd213c7e20b883da4c28ef63b287424fe83421c8c34e1c847431d093dd1c8c76a535462f2dea1050b8c2e226887e22f883da18ba1262888d8628f8fd2849a5122b080fa2f88c021f194923248d5a2f592261f987a638995c219494d65af8bda464878a94c88463628ee60cd8a090f3d48e4fe42e30b889a203e87e20f342e30f687e226880fa8f982e21bdce264c242e30f687e21f995c226880fa8f98d5e39b8be2300862e2b08b6a36189aa4628a3e0b8872226586721e2884e393a5323628dba16fa2ee3bca3e241986f63f58b422418a0118bc3da1f88601181c34e17f423708d8a26181423708d821608a98890b8c62e0b84cdf05185da89e420b082989a07f98b9082c21e08299bd330ce2e5334c935ac8f3653145ff17f9309305d3025314bdb1f986522b08be2300a12694487a63b549d3215930926acac240349a31f88ec9224e2620d1475b2a8826107ce12607c9fe50f6c8660f6875a3b292a6492475b0f688663b28ef60d0a5ca0f34723656821e6a243cf0d0878a2f887e639b8a222c0a0022148d020608fda65089d20ad82b20d189aa30588920138316022849a34583cd0f6c8663bd87222198c923b283da7f98aa2849825609881f32c78be239b89a20c58efa81b81f10f6c75a2198c963cd942235687e62c588663cd83da361899b42d943d0f6c8663cd94223048fd25768a6218a8a9650c890a0f68cc297243db2198f3650894322668c123f495da1f98d7e2f88c020c582762f3943e2b086522f687a63b5878a1e588460f68ee61ff93c11d6c7e635f835226c875a3618dc91d6cfd228f8a961f98be20c582761d649b338994991d6c75a26c8cd338994dd26cc62a26c8d5e2198e2630090a253d899a2f395022b086521e98ed61e28cc394c8d8a3a4a3d926cce2653b47a71e989b1324c7223248cb754f8c97389937d324c7220d9835238992992c5cfea4ed4a5f3898a5d268cbe22688a86877a0963d18e9a2c547231c888663bd4c430d494ed1c8cc922f888661c887e6052875a31089d22884723324872229c4c8f3588c8d324c7225154c8f421a0ae8e34c533f48c125098c8e31447232198eca2f887223248a2339b88522c08fda2888345324c75e2f888662e98fd23cd94f25388a6238a95062daa5123f094fa3f7906e3d9899a24294b6956860e19292a25184ad70d98ad5323e2ea5f5941650d8f664f24c5350989364e0472331088661d787e605289d23148721274ce6e2f792a621483422b883463f68b021e289d28988892465472339b8bde2e99fe62a8825681c8b122c78efa098a06e1c881f307c85d696c4c532da9fe62e94c432198ec930ae54a5364c0f38a94412edc2ae44d4ba72bd8ad52d7c21a08c9889089c22666c4b4b56993652cccb326254a730d49515297ca722974b3348299112c3ce225114af70d9a3952b8cbe280a8b223074ad74a7835249d4ac74c294d60d393f92adcbe28264aa708198b529aca6a29cc3660d6937d29ad272297c3524a64a170d48e224a749af567924d05bcd3a14f85b205b8d751c1c70626b476f33685de1db45a301885a1284ccae35c49af78c996a24b9e2525dc082348496b0069b9d255c02a85843032cb8301254c022011829112fc07e12f493f33685de646442b10a9c06649843a75b476f1db991905bcc3630e816e0fb48fb31480a28b248db2488ab921cccc62879f15118c0a211847172d88d4a646a2621c5480f0e09f5a30ea1851fcccc67c5477f191864e066476f410a2291d8dcce1009ded1cddd0677b850270a47173358a2d171ca7a46141df07785c677a840271347071c19e2a24c99651c1c92624a996d171c5c6077463771398d61129c2917bd10a40087624fe45c7107840a70a459f6d299ba14c9af107ac3e60fa802a61041df7329bc610d9cb502ecb6205181de02e80c228a9fea07a458b78d9c4a14c9a9d077cb320778a2a2ce9fe915ecd9a49e432704e81fa0c944e33038fed131df4a0cf44c3551835e51a416f00a84e1059cf16000c166000816d117c48211744bf81b811d118c05603a445f93083110cbdf6a0cb442b10a98d61119c4d10ac42e10a996d116c92223e43c707d81dd0ebc92234443a714e85be35191f9019e17a019418f14c9aad) (ReplayFast.packedGroup 6 0x52c490b0d78dc91b8d33a38892ee24292990a7c29e20486e254949570a78f8e549491f55f950a5a3964e1d6c80a0ef875a242c80a0ef9ca523be41e1dd40cb0ab8c0a39380ca1ca4893953a25921cc55a15a84da35c484f3749d9d20dd8aa6a4844a6b547a71358d81187d02618790724ab474321487411d6c8aa735474b3959a911d0cb022248b811c8c1f62bd45ef0fe85ed0c2c2020c246539728741171c1f617142bf17a8871033c2be033462f00d8ed9184c03685e460700f93a117fcc268b4453310889f1070c1da01081c1146c35253a44eb0dc93210f6ceea13a91d90b8da4614c9bfd07cc1f20db82e107cc1f24ff42e30da930d0b5d53a33d96310acc36e4e0420f0d9944d07cc37249d412351383664d140b76a49d5e1499e1502bc29e08340371f8803636b80b61f180ae0b88fd25328a3e0f681225b296de5ac93fa5a9946607c412300d8dae02b83da26680ae00d82e20b583da02d812236b82b25328a3e1f18fd2310835235694de07c95010f6c2d602b82e202d8c120f6884e3cd8cc10f6c2d602b968a37242e300d8dae0b582e22b182d60b8803636b8a690b8c2d600d8dae02d8c120b88c168f9893633042e300d8dae2e9968a2978c950b5cbe204880b628842b329c8a01060da6e0609db50a6d87e62189c65f2429766198aa27199a5060c9c6764417b1029909048c0361f180b605e81228839fde3f487e25328a3e36b818241f945a5e197762559719060c296060927a5dc89ce5d1429736b942251589ce50c41830608e2e09e975a4d79715060ce2e5ce412300d812205e934e38b906905ec7e200da20e060803636b812202d8c120a587e6389817a052429726b933a28589d1060cbe200d9006060831609d9fde2dd8b6a02d8296389862d0a5c182389803653290062c8833e092a02a36b80b61d787e665f879e0528d7e4aa418300d90062da8122522417b7f78fd23048f3630a851a54741231f8803636b8036883860200d8366883899a00da20e85b40b700d8bde80f803686f87e202d80364018b6a52240b702d81224fe80ae8fa4123048817a02b8f1d05ec0362d9412302d8036048817a0d6937e4e093722a18c1a388937505ec63a00d9eee296817a0d6938620d937d05ec35a4da412302d803653290062a18b222daa02a048943250d8e2250b41231f187ee18e8122222875e26641231fb8f9a3a1945e2c3945902dc0364018b6a0d9860102be20e00dc03602b81821f883da0a58ea63f493e64fa8c122d293fa0b8a2ea1fb93ee24280b65f593fe48893bd02de2ea4fb940238da0f100dc0ae0a583da2f887e20608c1226880fa4ff8b4a440925e4fa80368e693ee05f93be83b874902bc2960f687e202ba25e849899502bc2960f68be21f8818226880fa4fe925e0a685fe2da9076650812283793e602d80ae33a9f1e3938e4a4fb87421e2861205e9b390a6c6524d942970f68be21f881821f182960a68fd218182b20ca8f3632494665a98a6207c82d65b242b3181829a3f48be206082b20b5e512361922609382d50acc7e20f6829626886060a68fd20b18be20608c0233082e28ba83423a787421e283160ac824224746070a6a12617fc7e20f686010b5c3da2f887e21f985fe570429b0f687e230482d60a6832a181429b0a583da1f889a20a68be228882d70b18be21f881823008eca0b58b6a41da366650812200c80ae3a58e4a39088ee46242d70a58eba0d381820b186520a583da1f8829b38994d50a5c29a0f68be21f8818203496b61c88fd25aa8a621d68b6a9448d862ba96c209182765b7949233a876a0cf82960b5475b5b38e2a5b747230f687e20a682c62f8818230496de21380362dd8c1e2588e2a8c996cd0a6c3da1f881821c88fd28498aa281c807e7f38fd22f88f465aa96ce5b794925b0890a33a8abe0d08bf60a696691c8c1820b186520f687e226a46532f8994200d43db1f98be21c881821948fd21e983da1f88ef61d68c96970899a361824e489a51217f8b151c8c7e20f68ef61e986528498e2626643db1f886521e983da3bd89b10f6c7a619481820f687222688a03314945526cd3829709455255cd5a07cc27a07c42b30ac833d1e9cbe2194895684981823f48d8609387a6489a5121d683521f985fe26c49571d68352372491f7cba232936807e010a18e0a484c62b38a0e0918c3a3129fbe3419f111e9c3520b18652060875a03b8fd22f880d254594e233a87a653c8e2a29895062daa5122ba94fa09d82d62c18b0a7ff47a78498dc91d6c65206082e21f888523b24723194a2ea06082e23f487e28498aa22ad824206d958e3b283421e2a5ca1c897165d6965a294862275347231c89d5a2868d965d247231888a19194c9a203e86521c893a626880fa1948a5e2b5472319489a203e836632d836619489a203ea395194c9a203e8be206080366508a2117fcc022b086521e9891d146d4e253e94f218a8c8d0f6d33e091a11502bc0ae02d9f290acc3160ac95ad00dc3da)) (q (ReplayFast.packedGroup 6 0x512882a593817608e800e1fa80ae20a80fe39388321ca831243d84be1968e6e032812617f8ebe5c384260378cf2630443304b80fe4d0423b206823904bc35603f835e0039272807948903fc0fe3b187a600340ff003882e39a80fe1de87ea02b883222b84be1968cee04b8aba0268d161d99dfd04bc7ea003883202b88ae196882e39a80fe1de882a03285f503fce6a003882e1fa80ae03f8aba04b8ec622e84321968cee3459e9e171809a1e3412f39a80fe2ae800e1fa80ae20c88ae12f865a33b8d1619f812e186877277f9956038918519fc00e20ba01e1b840ff00380fe3b187a503fce6a00387ea02b882a20b883222b865a032861a275893a0da89aa03f461b1fa800e20c80ae22b8e6a20b861a3ef8b5642f902641c8e0635692660d7936d191e40e2b7400f918800d157c62636492ad12fc0ae3f9443302b881622e429f731990a10c9be1003c00e2faa45d08ec0ae928400f08e80ae0038ec644c8e6a157829e4a4400f1fa80ae90c874e227865a191823a1fa831281b83e612fa5a6863881639aa33a39ba54e920867e7b0826e013853a2dc8e128df808e3af875a0d1a002287a1d6003809a17186e51d6d2921b8c55e92c43bf20e8ec50bae4b2866976508ec7ea02b823a196a4910a7c29e24d87590a7ce2a49e423b02ba5c68dea1ba39a874e08e948a372835e1b8881d08ec81602ba5c68de8e6a98287ea302a33a39b88260e48b8e24287ba90d853a09f9ec28e88c3e3138c662dca13e0a788126d982ea2ae800e02687b60ef822e08e9895003ca0600346e31ba87b603f86e226647b71d9873a5a3429f0a78693264804e1ed869241448131ee87b695390527c5869222482aa92946e71b992f50efd2960ef9341202c40263b47df7229e0e10c999d1e9c0ae1f7a3551d3c0ae97e46e74d092ea1b9926d032c72a6d98b7e8a4882203243bf4bd92ea1d383be2029cb91e3d5b24a5477b54389365cc42a31de82a222d477b49d885651345f786d835e0a8927502be46202b44db27785690b5e00e835429f00e87a502bc2d623b87de17d80ae23b87de0a7866285ea436902878e206877a806a1e609b86f21368e0e1ba807e022856a7d090311e3c8ee02b829e1f7a17a1e386ea9028bea1cc80fe26686e2273478f90d87de85e866223ba33a7b0878e30fa5e234888710a7c29e20688269178bee02b88ee21d475b5438e2253f46e357589561d6429f0a7877a9178bee2fa80ae18689ae03f461b512937a24d941d0a7e45e2fb80ae23b86ea02ba45e1f7a01a19f861a2fa87320a794ae54486e2543429f2fb8bea57588120a7875b5a38e225a0461b9178bee2fa8ba202b88ee2448732247875a52b929654394ba53a94fe1868e3a2d38cee3568a6e396475b24d89961d6963521dc6ea3d888764de94ae544950e52ea1ba268487726c87321e3a1ba21d89cf92c977921dc99a25588765a349b35e094525dfa1ba388976d26bc0ae39a89ab0b192920d395b1266d59a59349975a3893659e490b0fa83e63139ec922de43a543487724d8e2249e481f54388135cc89365de46eb57494791b8c9a252e40af1f788ee02b85f71348646207a1e617da5351a2e11e17de5ae022855902bc2d602b42df39e9add0b5c82e8de82d502bc0ae0b795169028bea21d40af1f780ae20685f61b8877a1ba45f702b877a20687de39ba33a410a5327d1868a22a85f61bace264a442df0d580ae1de82de515a40a2fa8c0d0b7c0ae1de8c961f780ae206877a0b7835e18786e31988ec622d461f38992710b7ce6a1f780ae206877a23b8e6e8ce904294c9f461a288aa0b785f790d8e0e005807e5c142df36292523ef835e49c92564998b56187a20502bc0ae0b182d723b878d0a8c35686c40af02b82a24f8969a86ea1710a8c0ae1b888129028bea372a40a2fa88ee0a8958a38a95790a8c8ee1e3a40a2fa85f62ef8b9a2e586621f7a49690d88ee1cca5e20a882de0b982ee96b82620948e521358a3e7cd8bf2030901a4088b423e2901638c86ea0b59659204c0ae20488ee1e3a1ba0d794891b8c8ee1f7a33a1b8866285ea4367b08c3e9308871215c35e4e048134e0a1ba37246e323b878e86e855f242948902bc8ee3d880ae198855e496881622a889623b87de90da0ea0b9827e14f853a019831e80686962dc8e7a427455f02b88ee1e3866222a88961f7873286e855e215831e806867e0a78dc9157c7de8ce8e1609f831102bc8ee1b8878e9028bea2e68b9690d87de925a17a23b873297882a20b782e60bb827e96b826209484d628f89963949f3681580c22d08e321578e4638980ae3728e622f2881225590ae2d1964502bd71a54697765cf80ae5d749978cea3a22aaa3de81546e31b888ee1e3a1ba2658e2651f835e4b049972658e2652f835e4be49971cc8e262668996268c7322558dc9266d2ee25592991b8c8ee1e3a1ba39186e2215c856389835e546485721593511b8c82639b89121b8948a85c835e52f46e324286e1265c35e) (ReplayFast.packedGroup 6 0x41c7e206a812604188aa019410704984de1f881aa19583fa003814a51b83ea041839a18d4127072812613787e206a800e052823a05b88aa227a10e0e68e6692d831e1988d7e3b18ba23afa35a44782da14d858908ec3fa066c00e066416f0fe823a1e9818e14a98ee6ff842205b9be1072c7e206a83fa003814a8a3a4c60419fca06341070fe8d1615f8fd29318b7206a800e8a384de1f8865605288aa22782f60419ec22cb8b361068afe2528b62095a3a68068a9e0728ec5106c00e7f2412713787e206a83fa003814a17888aa51b923a049850614a9bf66389c3205b841a6f545e3003814a6b5853614a9eb28849c89137c7e245b800e137a4b635f458b10799e5049c3fa6a89a066a184fa100812605b9a21137c00e05287e206a824e137841204483fa345923a37aa359104c41216244df06a839f003839d125c00e35f44131e3852e14d9a010fac3fa0a785fe0efc7de0ef843610e99610efe04670f41ab1f883fa00381aa34581120ef8eb28f443bf0fe81aa0039f8610441ab0fe800e13783be06a83fa003916e40c849609443bf0fe800e1b8876506ac3fa003946e06a42ff3aa918d06ac7e2003814a3a087e20fe800e0bf8d7e89783be17881aa92383e9178c2fe64043bf0038d7e89787e222b83be22e457b53f89365d944df9789f59104ce8205242d775186c670042c340f90de2cd9ed21788be2437903e05385661ea80167b08c5a0b584120b084de0038ed20198652145c6c670f44df159814a3a0894a0d1441340f828605342d7009903e053856600690de7b08e722cf87aa3af841200380223168c3e3b682d5104c14a159a2163a042db14b853667c42ab1ad86ba712414f40f90de09b8e0e40f90de7b0826e053802600882aa0138c5a3138c3e2cda4520098bee181414f8508026008903e4379ec239c826e0aa804e053a35a0b682a63138c3e2f88bee15987aa13584de05283f63a0949e14583920d8835e26988b21fe866615e8ec63d284123ce47fb052933a38a8d5e4d3414f2cd8b2e2ee814e15947f7442900255247eb3b491a50bac0360ba47e7016985213c97c91f0dad672284fe74c405f017840623e429f0a787c210688091f0d9621019c3d1e9c7a613e95951e9dc5a1419a11063c18e7169a1214d9c91063c7a60639e511e9c52e14a9add1e3dc7a14a9ac90e4cd5e0e4473324b85311cbc72e1cc86ae77147331af872f6e5869e6e9465b32f8659145cd62357967d0e4cd6253c438b4cc838a2958a5a4ca438b4cc93260d0ca7e5c740477459e161439a9100fc4fe70f4023145802247585160088e2647740338509339008c3420d883421e3838e0e4836e00887c21fa40230d083720db85161e387a61f38bca3048c620e38046008803e0e28c5600c8ed2370872e459912243b88de8458a4e18887f605c92161f98a56365814a3578a091cbc3420db878e1e987ce1cc87fa38b872d1fec62220090b229147a70d0878e0d887a60db87eb38b90f285091491e9c84a80ba1c20db87e91ccc3860e48732469478f0d085161e98c1231a8c620e383863158c460e487c21e38ed21fea2e637088023649de27259e721a888424b791b91fec84a80ba1c2446836a43a472f43ea14246642af0ab872d1fac37243147a70d8915d1e3c38e0e487c249143430e383921e387fa0d087a61f091511e9d68a48b43431e3803603e87fa14583860e487ea437878a03e83420d487a50d0c0fa311834243c8366433970a8498da51fec51619891cd1fac9522fe47a75a291111e3c66214591ce48f87ea48f87a61838516473878e48d87ce398888a3e69fa62ff922d1fac8061fe915265f91b51e9c77a01085161e9838e0e18ece0f647b71ab86aa6dc47a700d87791e3c75e48b477b0e383869258765104c73a10445171f8838e0e485161ec47678658149145c3860e4851622590dd145c00e0528c620e383863118d76145475b30da1f51d4c0260e38f3d1b8e21215840431f98149009c042009a34a230a3368ca86e243091d11b8e34a230a33601090ca8d288c28cd804200990d9010cbd2009a34a01088c28cda3668ca8b2290a86e21d68f361d4475b8c0915913bc4ee4b246e348c883e455467f2d4a1fd13bc4ee9669a6d158d1a21588149196c33607b45671598afe052c14a19f95c1052c6e20db814a19695bd1d3c7ce77c472b87381c20d146e319886e1196e14219646e71ca8ec51b8c14a389960919fe44a19646632f880360c7465b47b814910cc60e10c84bd186d99e1019ce117dc5c67659da63759da9171c5c637a8dde76c45c72139d9912fde9a3798df27ab44333788df67a84427281a58264598dd08ed8aa684843a6b541775f3980d04bc12e66b85366c0412f14b852a671412767a9a3210d9a3d03fc53676d40df1439cfd003c7ea00340cb2f98ae502bcb5a42f400f003866202ba522924409b171809a5789315003c7ea83880ca03f800e20b9292807882e37240cb10c834e10c812e03f800e1fa80ae))) (q (q (ReplayFast.packedGroup 6 0x2c4868a0a484de7b8414b2eb8b9a27a412f08786161cc4107602980e2ee40bb16f9919026dc3e3959c8900ec03a22788aa22989b100ec03a1988666041819a077889e22a88a6183800e154881605280ba9318d161e0882e8e98f4a04b82da4b489ee0a8814e285833616b809a52b94b25298a561fd40bb02e800e48ea4b607540bb003814a199810692da15207582a207a80ba0b641eb199800e44781ea1c4a13d0a8c392502835621d40bb3958a46067409b51c936e1dc94ed00ec8a685e849600381de06688aa229860e0b68566205809a28f803a198a17a0c78bea3b1814a02e92920a88a0e388927a1fd8579053dc626ad852a78740bb2ae928e6d9916100ec8a6003819a15981de026866285e8aba0c487fa00e801a22a8e0e003801a19b811a7c2a16a053409b00381de229819a159881610480ba1f787163b0a17a026a0b60e240bb06688a6077800e1048566198a17a02e8399139ddee1439a79066e49e066844e11d889e22a800e02284e61c789fa09b8fca10fa1f20a444e7139889e229800e25a87b1139c89e229858a04184e5162df82077889e22a88a6003866e11d831216284e609f878e7b18dcd139c3121398dcd162c71e27e8fca139c08a09b8e0d0ecc81621388b90e8e02a39785890e6ca3e0e29ef602641df0e6889e29081de19588a60d1a17a139439b0778a4228f889e2b841df1988a42193865622981de85e8d1a5588a6e4af41df29481de290877e195889e22a88a600383b21b986da3758d5e16a839a1ce83a216f9c391b6c76270d9c626f688721b685ab16a96911d8c76214a8a1a0b648731f59c510ecc2a2357920d077c3b2077889e229800e20b8d3a21c41df195877e22a88a60038a220774a432298a26290487334c87b9154c8a62278e650ecc00e22a864e0ec88a60c486621df88721b99ec243743b315483b20bd4a432908a53193819b2298199290c8a685e866229088a616e85be195800e1049ed24a34a4710784366f64a4322985651dfca4222985b21df85650ecccae02283b1290c8a6289c00e85e81d5288c7d60a842db0b69485286da0a1009a25285dada793852a7234a0f0e48d62357926a5024a0b61b97c614a98051ebc8161eb474b1d29ad5281cd3a32b8d790b6c2da6a2852a70d459f1429add04bc12e1674a0305883820079ec525ac78e30f9ec1213c96a21340ff75e80fe69b49f300388060c449e711c8199278dd7e15649d329090810c2c5860c2455b8658559273c6fa86240f310682a680a80f21e6831102ec0ba00349b3198a4a115ace8215a49a32e887bd1cdc022845a18e13143a31cd83a26fa852e74443a313e850a70d421365c8e7a66941fb02a8751002c1fa00289a208498b1089c3a215a41fb07e8225133cd2a05084cd268c9a2415800926bcb1e96849ab5ef91c261a43032c48301268d0562d744f76b784f6691484311f88411fdcb56395a37288045ef17b87f5266c99a3798df27ae499b7a98dda7aa412b248812908fdc7224b98e9086c2220564213086820662441fb08481f9089ce8e08f8225265e1aa7af49936ff86ce6df493b1e689390bac6020ba89570dc9489254c9e2422494b7da99291edc7b62529c2524ed97e24e494b1b39b9924ee1ce1a541c307084c5247c03653a88665ab49134f992620dc940d242e5425ab48fb4dd836e53f48ef7439e0a1439a85237db261c9457b15e9279219c362219968a0ca803659988c385082e922ec43e27d48b78508dc907ed0563a381fa69748b383d846117dd05a35a44bf20a831510cc5f610c8dee12f48af69d86ae67848976e386ae75047431948045139c1da0e2414b1398741009c026052468b1a28149136c4da05245ff17f8149224c4e651b400f00381491c5c4e61c5480f139880d07ac4e607a40bb13980b9222c4e66314877139949d21cc4e652548571399391213c4e67ec484313990e120fc4e68dd483b139912d20cc4e636f482f1399fc920ac4e695848271399f85208c4e68a3457f15f8149205c4e62d8481394d8149202e5220524807139a4b9200cbaa05247fb139a2151f7c4e689847a7139a2111e3c4e6279478313989491d9c4e67d546e335b81491a4c4e67b3454f15381490e8c3a205246731399f99152c54a05245471518149150c542052453b14e814914fc53e052438313983810ecc4e60ec466b139866919bc4e619b465f1398671192c64a052456b15a8149156c55a05246471978149190c64205244d31348149135c4d605246371408fa5181c0220b8432f0ea832d009c0261a440f300980f1074c02607445ff0098891138c02613844c700984c5178c0263a8458b0099f490f7c0260f7457f00993d9140c0268fe44df0098cfd106c02638643eb0098da10b8c0267cd423b0098991072c02639d41ab0098c6d013c026013416f451a59214082e1049df0619141070418782049410705b8106067416f38a8e26850810655e41271f8a4b6198a4aa003866651b8d7e041814a490a359) (ReplayFast.packedGroup 6 0x60857904bc6861508a061e884be22b868615088421e8879e12f812e2259f8211c82a11a1c68665f85221a1997e00d85911a1c79e1e884be469878a80b852103bc03659980ee34346832269db63748dee76e4673022839519bdd6a4a19d75199c47220343d762883d503fc16203f46571b29ba9173c5de8a4419701085ce223866a17485b612f80361e69d2e06587e9173c88e1e587861bb84be010866a17385b606587b60b982550b6de8e37b9e8500cc0324d5419712f87a620a82d9064c61e3b340070648006065461f12f861e00e856a195800e20a84be0c4465712f86562758775195c4be00e8662924464f35183b918bceaa352461f12f8a25185c39e1e891961af88c903bc76a03b459316485cb00da2de21982b116ac03616a88661378e2e0acc2b254345ab8b78e2e16a84dd16bcbee075457b00d857916ae2565b145933899665162cb962e68709055cc7e055457b0df891e219836e4db45530da83724e345270dc950d148e14212e450b11c882913dc5b21a943cf2198f3658940ef03b83cd139c0a23389429137c8fa53344cf216900912fc7e218b44bb22d886618040ef21980ed12dc9ce84a441701b8c8a2719f7d0f7dba21ab9dc1086c056086439f1cb839a149839e481439b0e68c5d0b2e39218891aa18a880a59482ca4f28312106a2b90b2c62218a880a0db9651058d04604b84f66b784b61489ae26ab87de1e799ca6ae843e10583de1639ac219c8ca61e89ad669d869e6a4884211498aa3829a2904bc52614784f27949d3604b808a1e882c904bc5261479e5210f9e8e13c9d3619c816232987a27ac9dde1a79e162108452669812e73a44b73769add0f7c08a0f7441720a83df1e888ad0e7c6be1a79b810e6c6be1ab9a710b6c2da0ab415724b8cbe0558cf90e2c3de8e043832669db676e8dd6768437f24294c50dec0060ce43236258506644430778585366a4414f0dc836e05343030d6837251e42eb7229be210898ed0b6c8ae14382cb77786ae6ee42af74086ae6df42a30a88b1e81087950a8c7860ab87950a4dc9674e84fe6b8401780b85ce84540133b588ee46582920048b3288b801668c850a69e4017143853674140130a482a24658ed600480161439c9a113838230d8fe20c99b15005da1a68c844e20a838205899da30d80163ee83ee3f88faa17299b67da84ce6a340130a482a201888be31d837a32f80a2382829a50a82ca68c850a349859212d9a7a69f879a0049a710b2c2920a88e0a15b80a2108892e018919631e8fb63c380ea01181f600e865d0a8d1963b582a21438536742814a74142a34658ed66a09a32052850a139429b3d68fae3588c2d0a4d1963b59d126a2850677ba22e0a48b31004c6821a180110a4c50677b814a77d8c7e0a4882a0e081626e9872e30d80163ee8a023ea86d20ea9f6a50a9cc20fb8fe21729b3e1339e110a4c92e22f837e0fe844e7308cbe0558cfa38a8e1e1688faa0ea8c3212e902d055c92e412904e3eb8f0a30b8156118427b3959eb1077c352066414f18780327d48eb900cc7e200c86f64c3403305380320db819900cc7c609e81de00c929e6e482a64bfa3aa4b792f1077c7e2077427b1f88866077d30e00cce2e00c419b1879275053c0364d18e264d040972cb8b1206680960c18b9a0c58ac22b3a469025c39e19881de0538ac22eb8b9a0259f8a27d927a3b680962b09f8a0a641df07791e5053d1e605381df201854d053cac22b381de844827a0538ac20259f8a15287a2016850e5f08ada5ea427b2b080967e284162b08ace077c08a0a491ca0668b2e2c4a22e0c1414f053985e066869e61a414f2ec814e1139f8201687be152882a14382d9053c1de053808a0668ac22b38b2e2c482c9077c14e11d882a88b8bb214e87bd053cb9a0538bae2e68ac20259f8a27d81de06683022ca8b2e1c98ac20259f8a20882a261897be5e697e661989c624b827a50142a30a8873e0c882ea5ee43231a686d65f642eb2b080967e298565e5985a271892e50142a32b080967e282a20ba827a1a693d261542eb2b080967e297ea5fb978a271892e59b42a32b080967e297c25ea827a4f4419b47284721528b9a12f414b10f8549025c096052843e010414b0258ac285ea119025c19a0a8809602082ea0ff884226a839a0e286be5ea40972c48b262628ca626082a2066814a2ca8b2e2e683220ba8672209883a0259f0e1f884de26a88de19444df1f8936218b87e50e6c9aa1af97f10e2cd5214989aa1af97e10bacb9a0a888110b6d7aa1ab97b90a8cbb22eb8ac22b38b262e68b1202282920a8898a0e5a5e90a8cace2b0808a0a48b9a046811220a831e0038ac20ba41eb2558601066cb9a066a22e0c7419b066808a2c98b12262847a97f419b2c98b12066898a20881df152a111066cb9a053e22e0c8414b053814a2a68bae2c98b9a2c489f60ff8806020898a208a1121f88a763b687e5053c3862eb8b9a27d804215186e2153a11e022a11e2b28ac22b38b26)) (q (ReplayFast.packedGroup 6 0x15c8066208843e0bc86a612c80611a9c66e1a9800e206896a010466f1bd831d00cc03219b470700c87051cac0322e142cb00c82c91c9c0321d3471f00c8a15089c032089470b00c916d084c03208446f700c89a11b9c032373441300c8411049c03204942c300c82c10b5c0320b542ab00c82a91b8c0321de46db00c9ed1009c03200944db00c84d917fc03217f442b00c842913bc03213b46d300c91791b0c03220c46bb00c89e11abc03232e46a700c8e651a7c0321b0469b00ca58d1a4c032953468b00ca2d91a1c032752468300c880119ec03283a465b00ca1e5194c032774464f00c9f5d185c03238341cb00c81c9172c03268745af00c9bc516ac0326a5459f00c9a99165c03278b459300c996515ec032759456b00c9b45159c03278e456300c9e45156c0326aa455700c9e55152c032716454300c9c5514bc03267d452300c9c45144c032710450b00c8565141c03277344ff00c9ae512fc0326ec44bb00c9bad0c7c0320c7448b00c9e31117c03275b444b00c9d69107c0326a743ff00c9c490f8c03269443df00c99250f6c0326cd43d700c9af10f3c0321ef43b300c9d1d0e8c032651439f00c9b1d0e6c0326ab431b00c9e3d0c4c032792430f00c9df10bdc03275e40ff00c800e03f82f300c89f103fc61e03f404700c804648442d300c87b9055c032156406700c8065020c032144406300380627e08081018c0322798061052d9a67ac842273a40630038306018883614d814a669406300382d2018853605540636b09ade6b598aa68a8c8a24b806202893a90b4c00e05585360b498a90bbdac21419d250abc0320c4831e2e695a10a6c03203f418f198818d0a4c032158421b00ca40d07cc032329845d07bc92234541eb00c8569065c5e6193418f0488032794418700c9edd05dc0f284641670598f01001c336001416f00c818d048c61e3b6410700c888503cc03227540ef00c8a0a14b85365eb40df00c90dd032c0320c640b707c81225b5409b00ca179011c046020dd3614d9a45016c0320f84047141859d010c0320c4403f54b803704f821900cc02212f87e2020803e00d80ca2d9997e1e280320bb80f100dc03e02087e2008803665f878a0bb828a23080f207a403700d809900fc042020804612f805a30f87e200f91a67b0997e14880ed016c05a01084be02d804662f816d032ce2614885c9016c04612f80b6010808205d816e0c38d3234d9fbe041805a13f97c9026c5225994033389878a00c88c20dca59d020c046065804202d84be6df9b7213f99e1011c0de065804202d84be0119b7e67897f6025850e6ee8cae16b8855011c0de010882210f808202d84be1e3855620a850a30f80460fe844e0558186026821e032418702084be62a9ad66b09a2a1a7829a50a9a761b49ec1055d9a67a39eb26b79cea09e8155037c04206181ee15580dd07bc19601080b612f9b7e4239b8d065c19609d804216b8315065c1ee09d81961f885aa010827606587e202d84be65f878a1d041ef2faa079065c7e214880421f8808212fa02e6e4879a0bd87861ed8472065403f02d84be0119a92745880600f419702d84be0ab414b1129eb1032c14a02d84be152850e749882274ca23e3ed8f0e24b83fa1138462727409b02080b612f991e14399a5020c08202680ca12f9a921ae9a11032c29202684be06581ee0e681623b88c3e22b87960bc893a2bb80c90e6c09a0a484be67886ce684418702d84be06141ef02d84be07b429302d84be0b981961e581ef00388a221083d9065c0b612f848a11f81870f68041026c04212f808202d83da07b81860088036065848a1f8865e0e691be46984fe01f809a7b5879a1ca41ef061808202d84be01083da12481971f88679061c042061808202d802212f83da05b824209387e21248c9e19a819654a860a34b888a3319fba4f388fd061c39e04f808202d84be01083da13f87c209387e272081863778291061c4be0909b0a09381f64359be232f859602981ee0fe841e0659c3e71983360618f2e1b783d507bc59632f84be07d81ee1969c6617483cd0e7c08202d84be01083da1f8839b02d84be6ff89921ae9282745408388b808201083fe037416311f8975037c0b612f816276d80de69b42af0ab88ae13c88950c9c13a04b42a31a09eb67ac8dda76b412f01a8995032c6022198dc902dc7e21e780221a1854210f812e0a8808a0e880b603284b902dc68615082a204b84be1558bee0ec80221e7808a0e8869220a883e1e8839a425832619480b50e6c43e114878a26ba1f216a42a381c812f1a185421e88a0604b82a20e688920bd84760e7439b1a1854228187a204b82a21cb8af210f879e12f857a7e0839a1c786520f789c68d1927915ec6861508a0604b86160a8c6861e7802200d808a0e882a21644327150843e1e8879e12fa22e7e087821c786527839dfa7859b426a4832665842a3008879e1a1808a0e8852104bc6861508a0610f879e008812e022850a0e8852212f8162) (ReplayFast.packedGroup 6 0x23c468b24888f5031c98e031466f25f80c5187ca82031461b25780c5180c96203145e32a780c516dca92031457325980c5154c946031411704580c5149c8e603144eb23a80c5137c972031449f25e80c5106c95a03144032db80c50e5c02217842eb1f4836d05bc16e665417b0ba861a10e81790dfc0c67cc80b50cfc1d20cf410f04380b500ed1ea00e400b002825b09680b50a7c6c671d427b1009c75097c986031825e09e837e64c427b249893264b425f26180c6765993624a9d8506ec4de201943a0d487bd06dc9de95c416f7a7892e79f41537ac80ef669892e7a3409702580ed03eca8e031406368199ae07399e5011c4ea0c78bea18086621b6809a011a42a06ea4262ce82ba0a98a3a0648062463a25203e815205b850a19187aa1dd87e9054c04606e831e2fa8042022873503ec09a0168236041847e05340631798daa56d80f9011c06287081b6198809a064815219285b60758045054c662026825e01640630188152098997e19881921548105018c662010809a064829e0e1a456106839614e866a65f847a11c873a01887d209e87450e5c0420c78bea0e1841a961866d0a7c09a198819205b86463528042125997e1a2841a1d8877615c9e1a1f39229054c31e2fa866201084961b69f2e02681f614980c60648396093824a0cfa382821a1161a2849e05b8152191808e1dd80c6875a0920a785726d0996270f92da77e416f075816d127c08a8468152875847a19a43970108526031805a045849e022866206481061b88396106831e2faa586352866e29d82a1127c05a7cb809a07a814e91b849e65f83f5149c662026a2990c1c3060d68525176c61e1ae86f1155cb7e0314553155810e1cf40271a4802512dccce3318a35117c8061df440f627853666043b7010807e18542f330282f10dfdd8224b9d950dbc6621ce4303277a422010419b26280c5037c0de0db81990bcce6e25442af0f783021174013142847200441df1eb86c1016c662048805a0418251037c37e507405b01680c31c28791016c0de0778236010827e0a1805a1d480c20c78b960ab84b615486e5077c79203741af07782f1037c05a17687aa06b83b603741af0c78bee2fa85da01687aa08d866218087c21ab884606b840e1ba819e0d88e2a51d47c30648105176c686094c0f218042370948235152c54a2209c1913dc4f6176823708d80b51c1ccbe102a1d1154c702155451b1e88d5a1e644c315488020d993990dfc51a1f8436f304836e0df430324b85790acc30213041df0ac8352077944d1a9c9861c180c5077c3620ac419b4db83621e8414f07aa472055410304080c502dc0b6389814d02dc0b61f0929e07786a502dc0b643a87c64bc819a4d587c22069346026932e2be933604ca11607182e201047c74eb80b719880b5066c7c2066814d1cbc90e031419b1f1819a0db86625a2872e4a547c78509489162cb7603141df20681dd053c66205393421f19eda0db8f56066414f4d087c64d4814e4d3440377f8402736400f0038589154c00e15444df00384dd130c00e130481b0038ef50dfc00e0df45ef00385ed1fac00e1fa48170039531204c00e548480f00389a5202c00e7e346030038601201c00e8954803003954519ac00e19a46770038675197c00e19747f700394c51f9c00e5ac47e300396ad1f1c00e4c247c3003930d1efc00e5b147bb00396c91edc00e5b547b300396b51e9c00e55347a300393e91e7c00e4fe479b00393fd1e5c00e4fd479300387951e3c00e599478b00396251e1c00e535478300394d11dfc00e533477b00394d91ddc00e1e4477300388611d2c00e5b8474300396d11cfc00e1e2427b1d2853609e40b700380b5054c04e1358151044c11203146132d1a08d13bc9d23f38dd24b5429b26180c5020c4ee0a68a76020411b04680c50e2e13603140fb0a48a1205540c71dc80c61988775031c6620038612031838a214a02e24440c7184838a03187724a2936a03e8779184c38a03184ea33494e113ad7d639b88521aba4268df864d031c7720d8838a1d080fa1dc832a0d480c61d0438b184838a1dc84ea0e291f21dc877e5398042106873d1d8c00e3b48065184c6621d040c718480c50e2c6621dc87420e287611dfc3621dc477b0dc87411dcc00e5aa800e03c969e38896a51d8c3621d894dd0e2c7420dc838a053931d0e2c7420d8877a1dc910602682a690a838a38996322be96f51dec7420db8e2650547770db87411dcce2653847630dc836e65f931a504967602691062938e3e5bc962e3e783891d3c00e93b47435c48e265c3473f0db94191cec00e3b680651cbc00e359438b5c096fe03c8e225be41c30e281c11bcc6ce12f46bb1b1861d0fcc6f27b283f11a9e3c24d146571ad8655016c6ba01681550edc05a0ed461f15286ca6dc457300391f5155c00e1e144972e8831d0c1c00e8ad42f3003a2dd00edf16142400f187803a003816e026849503fc18e0c48dd215540630c1830d00ec0fe00e800e)))) (q (q (q (ReplayFast.packedGroup 6 0x14802a003861a154841a02e80ca03f92ba46340ff02e81761068602154861a003802a014812213a80ca3118c2213140cb3118c3e28781d207182a2138864a03285da7b08651032c0fe129871a1c480c903fc6fa1c080cb0228271017dfe2010405303c830100ac4d202e802a05e815617480ba014800e0478176180820900ac0ba00a800e06a8642032805e0ac40cb05d855202e805200381aa1978a3a00a86420328142182817602e800e06a802a190861a32a81b603f819221782b103fc0fe39e82031b19c9106dd5820dc87a5050c17606a817a18685c20508caa0489e6679c8dd279b414305d855202e805200381aa1978a3a00a8642032c1422e79fe203241ab02e815505ec7ee0b48bb2196868202e805291e850900ac02a010405f16e81da014865d00ac02a0fe8176186860202e81221e483bd014c9de142402b023828a06d802a0fe800e02e8052136850a16c8649014c28a00a83fa05d861a18080ba7f881220ef83f2194402b05d861a18080ba0488179003c17616d860210680ba0118042023805200384e61d18155003c05a191800e00aa13217b812200bc516019402b01083e600a802e0e58615003c00e0c7405305d8042186855218080ba06284e6092812206a850a081820217b9e160149c3e0179cc5081c38e77984d60b8420305d861a02e860206284e61e441ab010808e32a83ca0c7418b128805905dc042023831e05bc9da2fa8689050e142130413702e81e902ac14602a81e500cc56600c8df63798561047ca1e197406b1c88069035c6960f340bb026817501cc292051800901ac79a0d38779014c06a014992101ac06a644807214e811d014cdda37b995e014995501cd89601a99120e8852a14d98d229d995901ac4b20c884b201c806a05583865e6829234b8cae01180ba33681aa072823a0b4868e17c870e1dc800a0bca25102ec07201a805212a805901cc0d6655807265684e601a84b214283a239e8cc63498ca662583ae04f8416653809218683ca02e40d701c995a34984e612c83a237a995209298b6625850a0508e7a1058ee265340730ae83a101ad95e01a995201c8dd6377995a655854e04d407301a99526578de6648406b657806a64884b2625815604f80723dc9f7a056800201b89b665380d6378995501ad95e12c824a62d816e62581423dc9f7a056800201a806e26d98d2653854e035995a374995504dc1360e898d213e84b20629896142813e327815a4178f1285998f9062c4b20554137634806a625411f08198d1014d922625811e656829207a805237c9951014cca60e8851e331833262d820204e9962065994a21a858e06280520359f7a6538f8604d8f6a0fe83ad062c20226d85e200083ae7de83fa3e18f69047d9220e898961478cc634b811e0ad82c262d8a1e0af8232371991205589de17e813e653894a06242c30ad811e34b8c9e64883a2625851e33182020009f7a3e1823217885920eb8dc680e83fa15b99623da8eaa21a99490adcc9e0ad4233327a251014c3a2147826a643994e0149fad047cc9e64883a2625851e654823204780020adc9b6894411f64883a2625995208c825a6588d2e0478f127da82b6062d9220e8851e238854664485763a2411f17e83b902eccc6654818a0b0811e02e850a81a85be7c542c3654818a6568c860e88e7a08198d2329847a0e998960c899122708d2617d8001081c6c60e840bb02e811f04798961758aa502ec18a6588cc65e7979a625850a08180ba62d8e9a8da418b0e8818a0aec54e0adc6c6634426b01b990d05bd8b6644903a657411f11e8649022c3460d28662047a02a0ad82ba09aa02e0118752076809a12583b6023808a193812230f8b3a2c8816e914814e192848e0b0449b04886510d2e02a0ae86790d0c34a064411f80a82b609aa02e011811e0d181e60068615047c04602686621978342126a02a0ada02e04786620118122240449b1268156022a02a09aa02e185449b80a82b60ae826a80b80460d181461d483b6079808a13d85ba016873e126411f01f811e11d8642104c1d6104456700c848a37885650d0ca6e29683411d1ccde08d473b6688dea666416f0668a7a07d816d1cdccd606646f304580b51bacbe21628c1d1b0c26e0b986150fccc3e30d83f10dfcbe20df43172e783151abc36601143eb0fa8a29181c0861a2413304c860519dc72e28b41f707d88d9047c1f6047465f07d8ab1078c1f607841e707d81e5039c1f6039464b07d8675098c1f619740b709880b5095c25602d45e317880b516dc5b602d411704580b5044c11202d464719280b5164ca8a02d450f2a580b5092c24a02d424709180b5093c24e02d410b04280b506fc1be02d44e719180b503dc0f602d41b306c80b5069c1a602d424309080b5011c04602d440f1038591004c0120a441df30281dd0bbc2ee165442310884e5068c50e06843230c8836d0b7c2de0e64613206921913dc5b213d44f32f0861100dc4f200d466719985391a4c922) (ReplayFast.packedGroup 6 0x75853e01e8062016810a03d82460e384d601386c61b384fe09b86aa0f6409b075853e08d81d614f8ce601681d629d853e12884f602f84ae05183ca0fd86fe15f86e501ec07a0188ce602686c61a9409b34e84c501ec062006809a042807a07e806200686c61b384ba09b86aa141407b1b18569018c07a0188116026c1d614f8059018cd3a01e84c60158de20758a76006806271f9a0271a809a6f4809e0299afd027c01a29d8062015807a33c9c823789c7e0269bd234e84c671a81d6680806e0ff85ea22081361609c5e0bf83a5026ca7602c85ce11a8209018cd3a01e84c60158de20758a7614f8246016806271c85426c19a0e09a8f1a1b781ce6f7846a1ad9c39018c07a0918cf234e84c60158a76075809a01885226f39afa22085863d781cd018ccf2026809e01e824633a805601887ee21e83360d18785018c09e01581d629d853e0188882152851214b85ae179862e27f8309018c09e01e824601581d629d8ce605a99e6110806105ac09e0158a76075826a3c69f7a1b78f860738f6a6f89bca15b816a18b409f29d81d601e82460159b0a0f599ae6ba888201b8136160809e6bd816b143880904dc63e3e08f7e1b78f1647fa281026c07a075853e01680f6043824633a9f1a24f85de14384ce1e3407b0158de20758a7614f8ce601e809a003823e08da14e062409b01e8a7634e801a637892e1319c6901ecd3a339807a131829901ec0560758a7614f8ce600385b6025807a7c698f602698ae636988e63280a701b846e643409b339894e0269b0a66b9aea02787326be409f15b858218b9af5026d1e23bf8f020ea8f16643806101ecde271c98ea6c19a0e01b844609940570758a7614f801a3398056703800e702807a633892e16d8236025c1d629d853e026407b075853e0158a760069c0e0039c0a600807a016810e01184961b6866246280de024c8d206e407b0458059015c1d6015853e0069a5e024989209199b20039a5a01e83e2016809611a9a1602987061699a561ea86a269240970f886b26934093075853e015801a697800e696892e10e85b60ce80a20279a1602599b1015c1d634e853e339805602484c6097409333981d614f8a76320805600386c6024409b01684a2025c046337409310a83de0ab857a0de812d015cc8229d81d614f805604e812e0fe8cf210d81121e482d5015c1d614f801a1b1839e0918449006cdf6074801a075853e34e8a761319c0a1b18579006cdf60748dea0068136762401b006853a37a80560819c91015cdea1b1818d006c2ce3778dea1348dea37781d20b3801a01587de1c7843e7a2401b00687fa1c780927a240570b381d23778dea33980961c79b627a29ada05a8cb21d9844e11c873a0269ce6784853201585a61089e6a1b587aa77640970b38dea06380960748a3e33985be351866a1c581de0f09abe14a9c6e11d840e24c82990f0c66a28f82560458bea12f42cf0748df637a8a3e1719d8a1f781ea6998cb20248766002822e0268115074cdf637a8a3e07482ce10285c61f79b2a0f09a65102c2ce0748dde37a840a134c26208b85be6b6440b33988ce28f89260a682ce0748dde37a8242045866a16f9b620f09ad90b3c1d228f892631f8dea0b39ade1ba8121074c92631f8df637781d614f82ce0749a690b3c22e26f806e0b341d30758a7634e853e33988ce28f89260a68df60e983ca134918e47a872e074874e048a5f672c9a6e706840a26f8f51131ccaa0e9445b1cb80fd026c09a11641f702681f5104c09a10444c3026868912fc09a18144b3026869112ac09a8f140df02680dd053c09a05344a70268519126c09a28441d702681d50e4c09a0e44493026881d123c09a2ab44870268815106c09a20443f3026880d0f9c09a7d043cf026a5710f2c09a91b43c7026a4550efc09a91443bb026a2510edc09a7f843a70268d710e8c09a5074397026972d0e1c09a49e436f02694210d3c09a1f9434b02687e10cfc09a1ec432302694250c1c09a4db42a702694f104cc2a642481310c0c07e01042f31af84bd0b0c0b604381ad0aec09a45342b71f5818d0acc6f201642ab085878109cc09a1e883561fd424b06c850108ec7ca0db421702682161f842330269731085c9361d0420b0aa9c2d081c66204841ff0bd8e7a76d41d3162866d071e4660c441b7121849207a41ab06a9b3207f9a6d06ac22a08599c905eccca0eb406b0c1881a01a41770bd831237d8319050ccc612183ad033de827638df679e40cb24681b228b405f0088501014c09a25b402b14f84f6062400f19880f205d802a003861e017400f003865e276831d00acc3e0c78176003802a02e805207a864a13a850a15486022e68ba201080ca05086e609b85fe0339ec1050c0ba014850a1ea8141032c176149800e1978c06032802a186860210680ba05183c602f8fb212989ce050c0ba126411f1bb9ec1032c00e03280ff026865d032c176187805e05d8c4613a80ca2cb8ace0cf40cb048817613a8602)) (q (ReplayFast.packedGroup 6 0x30780f206e405f030837e048805300a80c20148a6200680821b6805e0244083094823a00a80c20148a62047801a03484e6095804226e8ee206981b232885720ed850a0e38635017cc9e0ee405300a801a03480c26b3805279f89ba075854e14f8c9e1399c8274a905e326813e737812e101869e1b491760209bb5014c01a3288052030825601081a606c805e0ed401b00a825200680c504dc00212440c700080c20ca837e1cb811e031855606b411f03480c2090810f1b68675006c0020068c12206893603d401b09480d203083620d4802a0008a62513a1425da88d204284e601095820068cf279d410b00a82520758d62041c7ca06340e300a8a6233c80e266240f70d4945503bc4b688640eb00a80020948a6207a815634e8006075814e0f98c720399c767659ac60c982ca06f9b59039c02a0948a6218c8cf276540df12d83ad034c002030832a01686620b040cf2c99181030c35a094407701d9a5d02cc02a7969e622719ab102bc35209440a721f8251023c2520dc808d028c86e094406301881f600d408f0d683664de408b0dc825101ec02a0758262926407700aa3f6766406f00a821a13b406307d845900dc5560468035000c02a1988001013c02a29b83fa039917500dc0c6003819900ac02a0cf802a01380360dc823100dc04600d404f00d802a011881a0d9832100dc02a0a9803600a835208c802a206832100dc02a0d882a500ac0360b18662037802a1ab803700d804e19883a1013c036206a1420e18e220e5403700a8372011804200d828a123403700a83065a2836d00ace260d3400300a80020488d5a00d82aa1d0804629b80620139e15018c742018804f013a1421da8795018c1d60aa80460489e0600380a61d0804f38887bd00dc00200d81221d7872500dc122000810600a803654280460d9944a005964e05f974e00fc132010403704882160ba835a041968a139819e1d5872500ace2600d802a29981220d7804e00a832a000878e95e8e2e1ee40370d8802b389802a00d803e00081220dc878a212808a01840372998122389803600f837201b80ae8bc879e85087b901bc3721898a66356902641c8dfe1578d8a4b1874900fc3721e14037389802b011878e011a14236c402307a802a05540030818001007c29e122401b02384c1000c02200081d60ad40030088002006801e0ef853e010809a0c7401b0008022006801f080818d006c0020078156006800600d401b000801e00f801a05d806e37d807901bdad608b9e9d006c01e000803e006822a6b5401b000815600f83ca378806e6b8801a0cc99c901bc00208a803f0bd86c670640370c486c67224003008801e02c80020719dae32b8a760ee81626b59d327ad999e04f803d000c01e00880b202e800232b8a7612683ba0588d1e01b803669b9dba64f821e73f9a6e01d859a930845272c40373789ae274e99aa04f80363c49f6a132406f49f8de2272400302c80ba00080ee11f8059000c2de02e9e8e01b80b207f80a20fe847e114821273a822201588b200040a30b782920a881fe1db80c20529cea08480a208880ea015816502cc0ba153847214e81c67a382de74d806e04f80c2084821e0568f1a7d88e2e16840230078d523578d5635681c637a8dee1a681fe003802211c853a0b780b201b80ce068813e15b8466192892e0938211033ce7a0ec40b339e8595029e1f28c981f6100401f07c801e008cd5a354850a01086521ea808a38b8386883a142037401f02983ca0ef83e63278d3a34c806600881ca0b486ee7b086961ae801e1208d21029c18e1b186ca72486726ee409f0338de279d409b196811e1bd409316d838901dda6e73f9b8e764813e01d9f6e97540830b98791018c6560bc830d015c29207a80ba06089ba01582da7a38dda7a482be0578235015c1ea02e89ba06082921b880566b78dee3769ad66b88ca6331806288685b5018ccc635187f217988fd015c05a27181ea02e872a01581ea02e89ba0188a3e013847e04140632719eb231f82a202081ea0fe80ba26e872a06082920a5815216d9f1a73a853232f84621888f023c38f923eb90120188cfa38887d9018c082003872a0a581ea1689eb2016805712086b6785404f01580627a983f2013831a6b382420109b5e01f813a024853a72086a21b486c277540937a99ace74a850a34980ba79f869a1054063015831a0758062153807b1b19c81018c05a0758056139804d015c046093824601680420fe8116043810a09d86620c7816e2fa8056018807a11788d209c407b13c81b9018c0d21ef834a25088d22f38ad20019d926d582ee2679f9e749405712984860d5841a1ed404f7689ace01381ea0e09ea602e8dee79f9e9e0f48ca6050404f62080460ac86da0168496532810e04280de0ae918a0249e7d006c17200181d614f81a9001c0061b18061001c1d60188c82015842e0138326378801a156841e0e6800e16783763d083aa3c981ce1729f1a24f89fe3aa85aa1638005013c09a) (ReplayFast.packedGroup 5 0x3588029031ca4a00a40c3298802902dca6600a40b329b8029027c0025d440930009769021c0025604083000945501cc002513406b0d88251018c002541405f000950d00dc002545403300094f9009c01a00981da8458031009c00600985b603e803600480620164037001802616d80fa1cb864a00d8011014c02a79b9aba2719e5d00fc02a0758d629474017005801100cc00603e801216d402700185b603e849e137801a00481320be401b000800601a85b5001c006006803e007c00201a401b0018662004c2520008372083400b094802a29b863a0758d620989d99001c002001837e011801a45780b2043800700480b600a80120068046198800601581ea002843203982520009482202847e1a14007002801a0118012009801e02084b2014800600a80e6298808629d80327679a5e7609cf623588d204f947605684563c4832e72a4033094888200c4053094802a298801a096825e06f8622573809d007c01200983b9001c02a0028a620048156001801d009ccae03a400b004805201783ba00a801a0118a6200480860178cc607b80520a481ea06d80560898196002807206c8025021c252075862a0e49d99017c01201780831b8a0360a0828e23181a6092405f094802a017862200486620148046006a21a03b891606f8a2a52b94aa43f8315017c02a004866229880521b89da2064a21a31389161b683e9014cc9e32981e9004c02a298805e0948046006801213981d60e48105004c002004804600686da03294c201481d6153948200a8a6233c842609e870a0c08129014c02a00486da03294c2298805233c9e966b189c679d80ba109827a021870a04a405300080460069481004c0121b68a31004c02a0338a620068c0609081be06981b21b68a2a2458052004805f07b84e611e8411004c02a0948a620908046061887e01784e600483921048666780405f0008042011915e52082e20389381014c02a0008a6201181d615384e60fb80521099481014cb3a2c68c9e05e401b03080d2006805207584e688e8081014c02a000801a33980d218380c20ca805e29880823628e0241e902a19f8936024923601480b306981b201082e206b4093000825220680f5014c002094802a03080d20068052020805e339860e2988d8a380907a40a867e064880a36e96521ff9e6235884e602c8ca20374083017825200a8a620d483620068ce6030832a01086da09d80ca28a8a322c689060698ff218480020208be25134083))) (q (q (ReplayFast.packedGroup 4 0x3a14220681f6001808a027806e0244017005813601a8016000c05e037800e7fd901e000a14203b8061005c01e006801600c850e00140170068016003401b2068c1203880ae02040170398035003c662048801a00380fe005802200b9c821b1831900bc3c602e80e9003c10a00884e6191804200a8556044a1420a1802e048800d00bc01a1d683b60ee8d22142803a1fc8735003c10a010802a0a1a142006801600b83ce12a800e012402f019810a010802213980a2029831e00b805203c803e14e87aa194403f142809a30fa4c100bc3be14f854e026802d00ac0460004023006803e011800200a8022006803e0a4805a0ef82b2091849601085562ed827e035403f005803d00ac05a08d81160468011008c01a005802229d80ba015812200a405703480fe01d402300881e900fc0d203f80270489da1008c1461b8810a0068d3a0f980420168022045810202a807e07081e1008c146062802202580be079401702d80c6027400b01180b207580ce03280fe7668016002401b00185b600680fa009807a0d0803d00ac05600a40f38f28029000c00206b40ef049802903ac9ba00a40e700a8f6609440e324d8029037cbc600a40d318e8251033c62a09440cb) (ReplayFast.packedGroup 1 0x180020b1808e00280da01380d200480c276f80861908025000c00201c801a04d4003022804601a8001004c016198801a0048045006c046)) (ReplayFast.packedGroup 0 0x19880020b1802a000836a00381f6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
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
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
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
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  intro h16 h26 h56 h58 h64 h70 h78 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u122 := (R u58 (m.sepC 57 (by decide)) 58)
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25211 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 42 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z991,(zp true [11,31,62] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1581,(zp false [17,23] [46] 0 1 (by decide)),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,23,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z177,(zp true [11,31] [16] 1 0 (by decide)),Z177,Z177⟩,⟨Z1102,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1102,Z1102⟩,⟨Z1782,(zp false [3,18,39] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2670,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z2670,Z2670⟩⟩,⟨⟨Z356,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z356,Z356⟩,⟨Z1198,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1198,Z1198⟩,⟨Z2017,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,⟨(R (R u56 Z2865 56) u64 64),(zp false [27,39,53] [] 0 0 (by decide)),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z615,(zp true [7,31,37] [] 0 0 (by decide)),Z615,Z615⟩,⟨Z1393,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1393,Z1393⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 48 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1007,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1007,Z1007⟩,⟨(R u93 Z1610 93),(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,29,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1126,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1126,Z1126⟩,⟨Z1863,(zp false [3,24,39] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z385,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z385,Z385⟩,⟨Z1228,(zp true [22,41,47] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨Z2050,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨bk107.2.2.2.1.1,(zp false [29,51,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u26 Z1417 26),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2241 107),(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 59 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1030,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1030,Z1030⟩,⟨(R u16 Z1639 16),(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z320,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z320,Z320⟩,⟨Z1153,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1153,Z1153⟩,⟨Z1885,(zp false [3,33,53] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R Z2785 u126 126),(zp false [23,33,39] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,14,22] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1257 26),(zp true [26,41,47] [] 0 0 (by decide)),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2076,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨Z3211,(zp false [33,51,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1456,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1456,Z1456⟩,⟨bk45.1.2.2.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 62 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1064 u29 29),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,6,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,27,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z340,(zp true [31,38] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1179,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1179,Z1179⟩,⟨Z1959,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z1959,Z1959⟩,⟨(R Z2835 u120 120),(zp false [24,27,33] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z559,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z559,Z559⟩,⟨(R u26 Z1324 26),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨Z953,(zp true [11,22,37] [] 0 0 (by decide)),Z953,Z953⟩,⟨(R u93 (R Z1518 u77 77) 93),(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,18,27] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 44 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z995,Z995⟩,⟨Z1591,(zp false [18,20] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨Z2435,(zp false [17,23,51] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z185,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z185,Z185⟩,⟨Z1106,(zp true [14,47,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,20,27] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2678 u124 124),(zp false [20,27,53] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z360,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z360,Z360⟩,⟨Z1203,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1203,Z1203⟩,⟨Z2025,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),Z2025,Z2025⟩,⟨bk113.2.2.2.2.1.2,(zp false [27,53,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(zp true [7,35,37] [] 0 0 (by decide)),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1401,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z1401,Z1401⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 51 5 (by decide)),Z35,Z35⟩,⟨Z1017,(zp true [11,47,62] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨(R u93 Z1614 93),(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(zp true [14,47] [16] 1 0 (by decide)),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨Z1136,(zp true [19,35,41] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨Z1870,(zp false [3,27,39] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2734,(zp false [23,27,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zp true [7,11,19] [] 0 0 (by decide)),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1233,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1233,Z1233⟩,⟨(R u56 Z2055 56),(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z3047 u124 124),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1423,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),Z1423,Z1423⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 59 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1034,(zp true [14,21,37] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1655,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z1655,Z1655⟩,⟨(R u58 bk49.1.2.2.2.2.2 58),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R u58 bk49.1.2.2.2.2.2 58),(R u58 bk49.1.2.2.2.2.2 58)⟩⟩,⟨⟨Z324,(zp true [22,35] [32] 0 1 (by decide)),Z324,Z324⟩,⟨Z1159,(zp true [21,22,35] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1889,(zp false [3,39,54] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2796 56),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [7,14,41] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1299 93),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2082,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),Z2082,Z2082⟩,⟨(R Z3236 u64 64),(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,19,37] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1464 u124 124),(zp false [3,23] [40] 1 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2312 45),(zp false [9,24,29] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,22] [16] 1 0 (by decide)),Z141,Z141⟩,⟨(R u93 Z1070 93),(zp true [14,31,47] [] 0 0 (by decide)),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1742,(zp false [3,17,27] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.2.1.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z344,(zp true [31,47] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1183,(zp true [21,35,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1972,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [7,21,35] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1360,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨Z2155,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2155,Z2155⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u120 120) u126 126)⟩,⟨⟨Z960,(zp true [11,26,35] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1534,(zp false [6,20] [40] 1 0 (by decide)),Z1534,Z1534⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 47 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z999,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z999,Z999⟩,⟨(R u93 Z1601 93),(zp false [20,29] [40] 1 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2484 u80 80),(zp false [17,24,29] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z189,(zp true [11,62] [16] 1 0 (by decide)),Z189,Z189⟩,⟨Z1110,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1110,Z1110⟩,⟨Z1837,(zp false [3,23,27] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z365,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z365,Z365⟩,⟨(R u56 Z1210 56),(zp true [22,31,47] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2038,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z2038,Z2038⟩,⟨(R u58 Z2958 58),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(zp true [7,35,62] [] 0 0 (by decide)),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1408,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1408,Z1408⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,23,30] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 54 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1021,(zp true [14,19,22] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1623,(zp false [27,33] [40] 1 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z270,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z270,Z270⟩,⟨(R Z1145 u70 70),(zp true [19,37,47] [] 0 0 (by decide)),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1876,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),Z1876,Z1876⟩,⟨(R u56 Z2750 56),(zp false [23,29,30] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(zp true [7,11,35] [] 0 0 (by decide)),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1241,(zp true [26,31,47] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u56 Z2061 56),(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨bk45.2.2.2.2.1.1,(zp false [30,39,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z787 16),(zp true [11,14,26] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u26 Z1427 26),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 61 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1038,(zp true [14,21,62] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1662,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1662,Z1662⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,23,27] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z329,(zp true [22,47] [32] 0 1 (by decide)),Z329,Z329⟩,⟨Z1164,(zp true [21,22,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk109.1.1.2.1.1,(zp false [3,53,54] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2827,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z2827,Z2827⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,14,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1312 26),(zp true [31,35,47] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2090,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),Z2090,Z2090⟩,⟨Z3242,(zp false [39,53,54] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨Z921,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z921,Z921⟩,⟨(R u93 Z1497 93),(zp false [3,39] [40] 1 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.2.1.1.1.1,(zp false [9,27,33] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),Z161,Z161⟩,⟨Z1091,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1091,Z1091⟩,⟨Z1756,(zp false [3,17,51] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z348,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z348,Z348⟩,⟨Z1188,(zp true [21,37,41] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1983,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),Z1983,Z1983⟩,⟨(R u56 Z2847 56),(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z599,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z599,Z599⟩,⟨Z1383,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1383,Z1383⟩,⟨(R Z2202 u122 122),(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2202 u122 122),(R Z2202 u122 122)⟩,(zb 0 1 (by decide))⟩,⟨⟨Z970,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z970,Z970⟩,⟨(R u93 (R u78 Z1548 78) 93),(zp false [9,23] [40] 1 0 (by decide)),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 48 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1003,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1003,Z1003⟩,⟨Z1605,(zp false [20,51] [40] 1 0 (by decide)),Z1605,Z1605⟩,⟨(R u49 Z2505 49),(zp false [17,27,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,(zp true [14,26] [16] 1 0 (by decide)),Z193,Z193⟩,⟨Z1114,(zp true [19,22,47] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1856,(zp false [3,23,39] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z369,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z369,Z369⟩,⟨(R u56 Z1219 56),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2046,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2046,Z2046⟩,⟨Z2999,(zp false [29,39,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z727 16),(zp true [7,38,47] [] 0 0 (by decide)),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1413,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z1413,Z1413⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 55 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1026,(zp true [14,19,37] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1630,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),Z1630,Z1630⟩,⟨Z2522,(zp false [17,33,54] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z300,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z300,Z300⟩,⟨Z1149,(zp true [19,41,47] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1880,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z1880,Z1880⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [23,29,53] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z455 u77 77),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1251 u120 120),(zp true [26,35,47] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2066 56),(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z797 16),(zp true [11,14,38] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1433,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1433,Z1433⟩,⟨bk107.2.1.2.1.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 6 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1042,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨(R Z1674 u80 80),(zp false [3,6,23] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.2.1.2.1,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z333,(zp true [22,62] [16] 1 0 (by decide)),Z333,Z333⟩,⟨Z1175,(zp true [21,26,37] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1939,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z1939,Z1939⟩,⟨Z2831,(zp false [23,53,54] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,19,35] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1318 26),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2099 u120 120),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3260,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z932,(zp true [11,21,47] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u93 (R Z1513 u77 77) 93),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [11,14] [16] 1 0 (by decide)),Z172,Z172⟩,⟨Z1098,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1098,Z1098⟩,⟨Z1778,(zp false [3,18,20] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R u56 Z2647 56),(zp false [20,23,29] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z352,(zp true [35,62] [16] 1 0 (by decide)),Z352,Z352⟩,⟨Z1192,(zp true [21,37,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R Z1993 u70 70),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2856 56),(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z611,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z611,Z611⟩,⟨Z1388,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1388,Z1388⟩,⟨(R Z2206 u122 122),(zp false [6,17,29] [] 0 0 (by decide)),(R Z2206 u122 122),(R Z2206 u122 122)⟩,(m.conC 5 (by decide))⟩,⟨⟨Z986,(zp true [11,31,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1577,(zp false [9,53] [40] 1 0 (by decide)),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,20,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 42 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z992,(zp true [11,35,37] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1582,(zp false [17,53] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,23,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z178,(zp true [11,31] [32] 0 1 (by decide)),Z178,Z178⟩,⟨Z1103,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1103,Z1103⟩,⟨Z1784,(zp false [3,18,51] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [20,27,29] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z357,(zp true [38,41] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1199,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1199,Z1199⟩,⟨Z2018,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z2018,Z2018⟩,⟨(R (R u56 Z2866 56) u64 64),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(zp true [7,31,47] [] 0 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1394,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z1394,Z1394⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,17,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1008,(zp true [11,41,62] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R u93 Z1611 93),(zp false [23,24] [40] 1 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1128,(zp true [19,31,47] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1864,(zp false [3,27,29] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.2.1.2.2.1,(zp false [23,27,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z386,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z386,Z386⟩,⟨Z1229,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1229,Z1229⟩,⟨Z2051,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),Z2051,Z2051⟩,⟨bk107.2.2.1.2.2.2,(zp false [29,51,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1419,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1419,Z1419⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 59 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1031,(zp true [14,19,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u16 Z1642 16),(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u58 bk49.1.2.2.2.1 58),(zp false [17,51,53] [] 0 0 (by decide)),(R u58 bk49.1.2.2.2.1 58),(R u58 bk49.1.2.2.2.1 58)⟩⟩,⟨⟨Z321,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Z321,Z321⟩,⟨Z1154,(zp true [19,47,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1886,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z1886,Z1886⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [23,33,51] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,14,31] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1258 26),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2077,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2077,Z2077⟩,⟨(R Z3232 u64 64),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,14,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,23,27] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [7,11] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1065,(zp true [14,31,37] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,9,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z341,(zp true [31,41] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1180,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1180,Z1180⟩,⟨Z1962,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z1962,Z1962⟩,⟨(R Z2836 u120 120),(zp false [24,27,53] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z565,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z565,Z565⟩,⟨(R u58 (R u26 Z1325 26) 58),(zp true [31,41,47] [] 0 0 (by decide)),(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (R (R (zl 63 1 [62,61,59,55,47] (by decide)) u120 120) u124 124) u126 126)⟩,⟨⟨Z957,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z957,Z957⟩,⟨Z1519,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z1519,Z1519⟩,⟨bk45.2.2.1.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z996,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z996,Z996⟩,⟨Z1592,(zp false [20,23] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨(R Z2456 u64 64),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z186,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z186,Z186⟩,⟨Z1107,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1107,Z1107⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R (R Z2679 u120 120) u124 124),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [38,62] [16] 1 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1205 56),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2026,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),Z2026,Z2026⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(zp true [7,35,47] [] 0 0 (by decide)),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1403,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1403,Z1403⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,20,27] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 53 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1018,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1018,Z1018⟩,⟨Z1616,(zp false [24,33] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.1.2.1.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z263,(zp true [14,47] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1139,(zp true [19,35,47] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z1873,(zp false [3,27,51] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u56 Z2745 56),(zp false [23,27,53] [] 0 0 (by decide)),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [7,11,22] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1235,(zp true [22,47,62] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R u56 Z2057 56),(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u58 Z3067 58),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R u58 Z3067 58),(R u58 Z3067 58)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u26 Z1424 26),(zp true [38,47,62] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(m.conC 0 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1035,(zp true [14,21,38] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1656,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1656,Z1656⟩,⟨(R u58 bk49.1.2.2.2.2.1 58),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R u58 bk49.1.2.2.2.2.1 58),(R u58 bk49.1.2.2.2.2.1 58)⟩⟩,⟨⟨Z325,(zp true [22,38] [32] 0 1 (by decide)),Z325,Z325⟩,⟨Z1160,(zp true [21,22,37] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1890,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z1890,Z1890⟩,⟨(R u56 Z2797 56),(zp false [23,39,51] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z512,(zp true [7,14,47] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R Z1304 u90 90),(zp true [26,47,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2084,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2084,Z2084⟩,⟨Z3238,(zp false [39,51,53] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z883,(zp true [11,19,41] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R (R Z1465 u90 90) u124 124),(zp false [3,24] [40] 1 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [7,22] [32] 0 1 (by decide)),Z158,Z158⟩,⟨(R u93 Z1076 93),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1744,(zp false [3,17,29] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨bk113.2.1.1.2.1,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z345,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),Z345,Z345⟩,⟨Z1184,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1184,Z1184⟩,⟨Z1975,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨(R u56 Z2843 56),(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z589,(zp true [7,21,37] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1362,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z1362,Z1362⟩,⟨(R u58 Z2169 58),(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),(R u58 Z2169 58),(R u58 Z2169 58)⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u120 120) u124 124)⟩,⟨⟨Z962,(zp true [11,26,37] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u26 Z1537 26),(zp false [6,23] [40] 1 0 (by decide)),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 47 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1000,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1000,Z1000⟩,⟨(R u93 Z1602 93),(zp false [20,30] [40] 1 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2485 u80 80),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z190,(zp true [11,62] [32] 0 1 (by decide)),Z190,Z190⟩,⟨Z1111,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1111,Z1111⟩,⟨Z1849,(zp false [3,23,29] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z366,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z366,Z366⟩,⟨(R u56 Z1211 56),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2041,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z2041,Z2041⟩,⟨(R u58 (R u26 Z2959 26) 58),(zp false [29,33,39] [] 0 0 (by decide)),(R u58 (R u26 Z2959 26) 58),(R u58 (R u26 Z2959 26) 58)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [7,37,38] [] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1410,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1410,Z1410⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 55 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1022,(zp true [14,19,26] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1625,(zp false [27,51] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z271 u14 14),(zp true [14,62] [16] 1 0 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1146 u70 70),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1877,(zp false [3,29,33] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2754,(zp false [23,29,33] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,11,37] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1244,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1244,Z1244⟩,⟨(R u56 Z2063 56),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z794 16),(zp true [11,14,31] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u26 Z1428 26),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk43.2.2.1.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 7 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1039,(zp true [14,22,38] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1666,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z1666,Z1666⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z330,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),Z330,Z330⟩,⟨Z1165,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z1165,Z1165⟩,⟨bk109.1.1.2.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2828,(zp false [23,51,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,19,22] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u58 (R u26 Z1314 26) 58),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨Z2093,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2093,Z2093⟩,⟨Z3244,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3244,Z3244⟩⟩,⟨⟨Z922,(zp true [11,19,62] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u93 Z1501 93),(zp false [3,39] [46] 0 1 (by decide)),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk109.2.1.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),Z162,Z162⟩,⟨Z1095,(zp true [14,35,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1769,(zp false [3,17,53] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨Z2628,(zp false [18,53,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z349,(zp true [31,62] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1189,(zp true [21,37,47] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1986,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z1986,Z1986⟩,⟨(R u56 Z2850 56),(zp false [27,29,30] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z605,(zp true [7,21,62] [] 0 0 (by decide)),Z605,Z605⟩,⟨Z1384,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1384,Z1384⟩,⟨Z2203,(zp false [6,9,29] [] 0 0 (by decide)),Z2203,Z2203⟩,(m.conC 1 (by decide))⟩,⟨⟨Z983,(zp true [11,31,35] [] 0 0 (by decide)),Z983,Z983⟩,⟨(R u93 (R u78 Z1553 78) 93),(zp false [9,27] [40] 1 0 (by decide)),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨bk109.2.1.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 48 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1004,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1004,Z1004⟩,⟨Z1606,(zp false [20,53] [40] 1 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.1.1.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z194,(zp true [14,26] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1115,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1115,Z1115⟩,⟨Z1858,(zp false [3,23,51] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1220 56),(zp true [22,37,47] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2047,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2047,Z2047⟩,⟨bk43.2.2.2.2.1.2,(zp false [29,39,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u26 Z1414 26),(zp true [37,47,62] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 9 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1027,(zp true [14,19,41] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨(R u16 Z1631 16),(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z308,(zp true [21,37] [16] 1 0 (by decide)),Z308,Z308⟩,⟨Z1150,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1150,Z1150⟩,⟨Z1881,(zp false [3,30,39] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [23,29,54] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z459,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z459,Z459⟩,⟨(R Z1252 u120 120),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2067,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),Z2067,Z2067⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [33,39,51] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,14,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1444,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1444,Z1444⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1045,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1045,Z1045⟩,⟨(R Z1675 u80 80),(zp false [3,6,27] [] 0 0 (by decide)),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2575,(zp false [18,27,29] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z334,(zp true [26,47] [16] 1 0 (by decide)),Z334,Z334⟩,⟨Z1176,(zp true [21,26,38] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1943,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨Z2832,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z2832,Z2832⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,19,37] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u58 (R u26 Z1320 26) 58),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R u58 (R u26 Z1320 26) 58),(R u58 (R u26 Z1320 26) 58)⟩,⟨(R Z2100 u120 120),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3261,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 (R Z1515 u77 77) 93),(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [11,14] [32] 0 1 (by decide)),Z173,Z173⟩,⟨Z1099,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1099,Z1099⟩,⟨Z1779,(zp false [3,18,23] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2648,(zp false [20,23,39] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z353,(zp true [37,41] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1193,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1193,Z1193⟩,⟨(R Z1994 u70 70),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2859 56),(zp false [27,33,53] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [7,26,47] [] 0 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1389,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1389,Z1389⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,17,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(m.conC 9 (by decide))⟩,⟨⟨Z988,(zp true [11,31,47] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1578,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,20,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 42 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z993,(zp true [11,35,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1589,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,23,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z179,(zp true [11,38] [32] 0 1 (by decide)),Z179,Z179⟩,⟨Z1104,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1104,Z1104⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [20,27,33] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [38,47] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1200,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1200,Z1200⟩,⟨Z2020,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z2020,Z2020⟩,⟨Z2893,(zp false [27,51,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1395,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1395,Z1395⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 51 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1009,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1009,Z1009⟩,⟨(R u93 Z1612 93),(zp false [23,27] [40] 1 0 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,41] [16] 1 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1132,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1132,Z1132⟩,⟨Z1866,(zp false [3,27,30] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.2.2.2.2,(zp false [23,27,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z389,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z389,Z389⟩,⟨Z1230,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1230,Z1230⟩,⟨(R u56 Z2052 56),(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z776 u77 77),(zp true [7,47,62] [] 0 0 (by decide)),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1420,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z1420,Z1420⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 8 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1032,(zp true [14,21,22] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨(R Z1647 u64 64),(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z322,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),Z322,Z322⟩,⟨Z1155,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1155,Z1155⟩,⟨Z1887,(zp false [3,39,51] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2787,(zp false [23,33,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,14,35] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u93 Z1292 93),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2079,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2079,Z2079⟩,⟨(R Z3234 u64 64),(zp false [33,53,54] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,19,22] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1462 u90 90) u124 124),(zp false [3,9] [40] 1 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1067 u29 29),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,17,18] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z342,(zp true [31,41] [32] 0 1 (by decide)),Z342,Z342⟩,⟨Z1181,(zp true [21,35,37] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1964,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),Z1964,Z1964⟩,⟨(R Z2837 u120 120),(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,19,62] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u58 (R u26 Z1326 26) 58),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124) u126 126)⟩,⟨⟨Z958,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z958,Z958⟩,⟨(R u26 Z1530 26),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk45.2.2.1.1.2.2,(zp false [17,18,30] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 47 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z997,(zp true [11,35,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R u93 Z1599 93),(zp false [20,24] [40] 1 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2482,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z2482,Z2482⟩⟩,⟨⟨Z187,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),Z187,Z187⟩,⟨Z1108,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1108,Z1108⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [20,29,53] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z363,(zp true [41,47] [16] 1 0 (by decide)),Z363,Z363⟩,⟨Z1207,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1207,Z1207⟩,⟨Z2028,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),Z2028,Z2028⟩,⟨(R Z2942 u122 122),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1404,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1404,Z1404⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,23,27] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 53 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1019,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1019,Z1019⟩,⟨Z1617,(zp false [24,51] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.1.1.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1142 u70 70),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1874,(zp false [3,27,53] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨(R u56 Z2748 56),(zp false [23,27,54] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z402 u70 70),(zp true [7,11,26] [] 0 0 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1238,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1238,Z1238⟩,⟨(R u56 Z2059 56),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z3077 u64 64),(zp false [30,33,39] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z785 16),(zp true [11,14,19] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u26 Z1425 26),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,39,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 1 (by decide)),Z88,Z88⟩,⟨Z1036,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1036,Z1036⟩,⟨Z1658,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z1658,Z1658⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,20,27] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z326,(zp true [22,41] [16] 1 0 (by decide)),Z326,Z326⟩,⟨Z1161,(zp true [21,22,38] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk45.1.1.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2807,(zp false [23,39,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u26 Z1310 26),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2086,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2086,Z2086⟩,⟨Z3239,(zp false [39,51,54] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R u26 Z894 26),(zp true [11,19,47] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u93 Z1493 93),(zp false [3,27] [40] 1 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [7,31] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R u93 Z1077 93),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1754,(zp false [3,17,33] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z346,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z346,Z346⟩,⟨Z1186,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1186,Z1186⟩,⟨Z1980,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z1980,Z1980⟩,⟨(R u56 Z2844 56),(zp false [24,53,54] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z593,(zp true [7,21,38] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1365,(zp true [31,47,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u58 Z2175 58),(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),(R u58 Z2175 58),(R u58 Z2175 58)⟩,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u120 120) u124 124) u126 126)⟩,⟨⟨Z967,(zp true [11,26,47] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R (R Z1543 u14 14) u29 29),(zp false [9,18] [40] 1 0 (by decide)),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨bk109.2.2.1.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 47 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1001,(zp true [11,37,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1603,(zp false [20,33] [40] 1 0 (by decide)),Z1603,Z1603⟩,⟨bk49.1.1.1.2.1,(zp false [17,27,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z191,(zp true [14,21] [32] 0 1 (by decide)),Z191,Z191⟩,⟨Z1112,(zp true [19,22,37] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1850,(zp false [3,23,30] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z367 16),(zp true [41,62] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u56 Z1216 56),(zp true [22,35,47] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2043,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),Z2043,Z2043⟩,⟨(R u58 (R u26 Z2962 26) 58),(zp false [29,33,51] [] 0 0 (by decide)),(R u58 (R u26 Z2962 26) 58),(R u58 (R u26 Z2962 26) 58)⟩⟩,⟨⟨Z724,(zp true [7,37,47] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1411,(zp true [37,41,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 55 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1023,(zp true [14,19,31] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1627,(zp false [27,53] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zp true [14,62] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1147 u70 70),(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1878,(zp false [3,29,39] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2759,(zp false [23,29,39] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,11,41] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1249 u120 120),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2064,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z2064,Z2064⟩,⟨bk109.2.2.2.2.2.1,(zp false [30,53,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z795 16),(zp true [11,14,35] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u26 Z1429 26),(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,17,27] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 61 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1040,(zp true [14,22,41] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1669,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),Z1669,Z1669⟩,⟨bk113.1.2.2.2.1,(zp false [18,23,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z331,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z331,Z331⟩,⟨Z1167,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1167,Z1167⟩,⟨bk109.1.1.2.1.2,(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2829,(zp false [23,51,54] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,19,26] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u58 (R u26 Z1316 26) 58),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨(R Z2096 u120 120),(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3246,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z930 u90 90),(zp true [11,21,22] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u93 Z1503 93),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),Z164,Z164⟩,⟨Z1096,(zp true [14,37,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1773,(zp false [3,17,54] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨(R u56 Z2645 56),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z350,(zp true [35,37] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1190,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1190,Z1190⟩,⟨(R Z1991 u70 70),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2852 56),(zp false [27,29,51] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z606,(zp true [7,22,47] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1385,(zp true [35,37,38] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R Z2204 u122 122),(zp false [6,17,18] [] 0 0 (by decide)),(R Z2204 u122 122),(R Z2204 u122 122)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z984,(zp true [11,31,37] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R u78 Z1559 78),(zp false [9,33] [40] 1 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,20,27] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 48 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1005,(zp true [11,41,47] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1607,(zp false [20,54] [40] 1 0 (by decide)),Z1607,Z1607⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1122,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1122,Z1122⟩,⟨Z1859,(zp false [3,23,53] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.1.1.1,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1221 56),(zp true [22,38,47] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2048,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨bk43.2.2.2.1.2.1,(zp false [29,39,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z750,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z750,Z750⟩,⟨(R u26 Z1415 26),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,27,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 55 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1028,(zp true [14,19,47] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R u16 Z1633 16),(zp false [33,53] [40] 1 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u58 bk49.1.2.2.1.1 58),(zp false [17,39,53] [] 0 0 (by decide)),(R u58 bk49.1.2.2.1.1 58),(R u58 bk49.1.2.2.1.1 58)⟩⟩,⟨⟨Z309,(zp true [21,41] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1151,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1151,Z1151⟩,⟨Z1882,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z1882,Z1882⟩,⟨(R Z2783 u120 120),(R (zp false [23,29,63] [] 0 0 (by decide)) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u26 Z475 26),(zp true [7,14,19] [] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1253 u120 120),(zp true [26,37,47] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2068 56),(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u58 Z3176 58),(zp false [33,39,54] [] 0 0 (by decide)),(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1445,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1445,Z1445⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,20,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 62 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1046,(zp true [14,26,47] [] 0 0 (by decide)),Z1046,Z1046⟩,⟨(R Z1677 u80 80),(zp false [3,6,30] [] 0 0 (by decide)),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,27,30] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z335,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z335,Z335⟩,⟨Z1177,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1177,Z1177⟩,⟨Z1955,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,⟨Z2833,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z2833,Z2833⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,19,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u58 (R u26 Z1322 26) 58),(zp true [31,37,62] [] 0 0 (by decide)),(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,⟨(R Z2101 u120 120),(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3262,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z3262,Z3262⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [11,22] [16] 1 0 (by decide)),Z175,Z175⟩,⟨Z1100,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1100,Z1100⟩,⟨Z1780,(zp false [3,18,27] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2652,(zp false [20,23,53] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z354,(zp true [37,47] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1194,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1194,Z1194⟩,⟨(R Z1995 u70 70),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1390,(zp true [35,38,41] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk43.2.1.1.1.1,(zp false [6,17,33] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z989,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z989,Z989⟩,⟨Z1579,(zp false [17,20] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,20,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 42 4 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z994,(zp true [11,35,47] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1590,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,23,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z184,(zp true [11,47] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1105,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2677 u120 120),(zp false [20,27,51] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z359,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z359,Z359⟩,⟨Z1201,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨Z2021,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z2021,Z2021⟩,⟨(R u58 bk49.2.2.2.1.1 58),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),(R u58 bk49.2.2.2.1.1 58),(R u58 bk49.2.2.2.1.1 58)⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1397,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2225 43),(zp false [6,18,23] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 51 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1016,Z1016⟩,⟨(R u93 Z1613 93),(zp false [23,51] [40] 1 0 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.1.1.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1134,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1134,Z1134⟩,⟨Z1869,(zp false [3,27,33] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.2.2.2.1,(zp false [23,27,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z398,(zp true [7,11,14] [] 0 0 (by decide)),Z398,Z398⟩,⟨Z1232,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1232,Z1232⟩,⟨Z2054,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z2054,Z2054⟩,⟨bk107.2.2.2.2.2.1,(zp false [29,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1422,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1422,Z1422⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 59 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1033,(zp true [14,21,35] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1653,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1653,Z1653⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z323,(zp true [22,31] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1156,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨Z1888,(zp false [3,39,53] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2795 56),(zp false [23,33,54] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,14,38] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1293 93),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2080,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2080,Z2080⟩,⟨(R Z3235 u64 64),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,19,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1463 u90 90) u124 124),(zp false [3,20] [40] 1 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [7,14] [16] 1 0 (by decide)),Z139,Z139⟩,⟨(R Z1068 u29 29),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1731,(zp false [3,17,23] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z343,(zp true [31,47] [16] 1 0 (by decide)),Z343,Z343⟩,⟨Z1182,(zp true [21,35,38] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1967,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z1967,Z1967⟩,⟨(R Z2838 u120 120),(zp false [24,29,39] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z579,(zp true [7,21,22] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R u58 (R u26 Z1327 26) 58),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126)⟩,⟨⟨Z959,(zp true [11,26,31] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u26 Z1532 26),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk45.2.1.2.2.1,(zp false [17,18,33] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 47 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z998,(zp true [11,37,47] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u93 Z1600 93),(zp false [20,27] [40] 1 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R Z2483 u80 80),(zp false [17,24,27] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z188,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z188,Z188⟩,⟨Z1109,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1109,Z1109⟩,⟨Z1833,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z1833,Z1833⟩,⟨Z2681,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z364 16),(zp true [41,47] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u56 Z1208 56),(zp true [22,26,47] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2032,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨(R u58 (R u26 Z2950 26) 58),(zp false [29,30,53] [] 0 0 (by decide)),(R u58 (R u26 Z2950 26) 58),(R u58 (R u26 Z2950 26) 58)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨Z1407,(zp true [37,38,47] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.2.1.1.1.1,(zp false [6,23,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 53 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1020,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1020,Z1020⟩,⟨Z1618,(zp false [24,53] [40] 1 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,30,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1144 u70 70),(zp true [19,37,41] [] 0 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1875,(zp false [3,27,54] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2749 56),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zp true [7,11,31] [] 0 0 (by decide)),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1239,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1239,Z1239⟩,⟨Z2060,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨Z3105,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z786 16),(zp true [11,14,21] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u26 Z1426 26),(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 61 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1037,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1037,Z1037⟩,⟨Z1660,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z1660,Z1660⟩,⟨bk113.1.2.2.1.1,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z328,(zp true [22,41] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1163,(zp true [21,22,41] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2813,(zp false [23,39,54] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u58 (R u26 Z1311 26) 58),(zp true [31,35,41] [] 0 0 (by decide)),(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,⟨Z2088,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2088,Z2088⟩,⟨Z3241,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3241,Z3241⟩⟩,⟨⟨Z906,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z906,Z906⟩,⟨(R u93 Z1494 93),(zp false [3,27] [46] 0 1 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.1.2.2.2.1,(zp false [9,27,29] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [7,47] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R u93 Z1082 93),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,(zp false [3,17,39] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z347,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z347,Z347⟩,⟨Z1187,(zp true [21,35,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1981,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,⟨(R u56 Z2846 56),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z594,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z594,Z594⟩,⟨Z1371,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1371,Z1371⟩,⟨Z2177,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),Z2177,Z2177⟩,(m.conC 0 (by decide))⟩,⟨⟨Z968,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z968,Z968⟩,⟨(R u93 Z1547 93),(zp false [9,20] [40] 1 0 (by decide)),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 10 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1002,(zp true [11,38,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1604,(zp false [20,39] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,27,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z192,(zp true [14,22] [32] 0 1 (by decide)),Z192,Z192⟩,⟨Z1113,(zp true [19,22,41] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1853,(zp false [3,23,33] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.2.1,(zp false [20,51,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u56 Z1217 56),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2044,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨(R u58 (R u26 Z2965 26) 58),(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),(R u58 (R u26 Z2965 26) 58),(R u58 (R u26 Z2965 26) 58)⟩⟩,⟨⟨(R u16 Z726 16),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1412,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨bk107.1.2.2.1.1,(zp false [6,23,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 55 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1024,(zp true [14,19,35] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨(R u16 Z1628 16),(zp false [29,53] [40] 1 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2521 113),(zp false [17,33,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z273 u14 14),(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1148,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1148,Z1148⟩,⟨Z1879,(zp false [3,29,51] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2770,(zp false [23,29,51] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,11,47] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1250 u120 120),(zp true [26,35,37] [] 0 0 (by decide)),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u56 Z2065 56),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,14,37] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1430,(zp true [41,47,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 62 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1041,(zp true [14,22,47] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨(R Z1672 u80 80),(zp false [3,6,17] [] 0 0 (by decide)),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z332,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z332,Z332⟩,⟨Z1168,(zp true [21,22,62] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2830,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,19,31] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u58 (R u26 Z1317 26) 58),(zp true [31,37,47] [] 0 0 (by decide)),(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨(R Z2098 u120 120),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3258,(zp false [51,53,54] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R Z931 u90 90),(zp true [11,21,35] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u93 Z1507 93),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,29,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [7,62] [16] 1 0 (by decide)),Z165,Z165⟩,⟨Z1097,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1097,Z1097⟩,⟨Z1774,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z1774,Z1774⟩,⟨(R u56 Z2646 56),(zp false [20,23,27] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z351,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z351,Z351⟩,⟨Z1191,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1191,Z1191⟩,⟨(R Z1992 u70 70),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2853 56),(zp false [27,29,53] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z607,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z607,Z607⟩,⟨Z1387,(zp true [35,37,47] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨(R Z2205 u122 122),(zp false [6,17,23] [] 0 0 (by decide)),(R Z2205 u122 122),(R Z2205 u122 122)⟩,(zb 0 4 (by decide))⟩,⟨⟨Z985,(zp true [11,31,38] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1572,(zp false [9,51] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,20,29] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 48 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1006,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1006,Z1006⟩,⟨Z1608,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z1608,Z1608⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1125,(zp true [19,26,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1862,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Z1862,Z1862⟩,⟨bk113.2.2.2.1.1,(zp false [23,24,27] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z372,(zp true [47,62] [16] 1 0 (by decide)),Z372,Z372⟩,⟨Z1222,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1222,Z1222⟩,⟨Z2049,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u26 Z1416 26),(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,27,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1029,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1029,Z1029⟩,⟨(R u16 Z1637 16),(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,39,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z310,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),Z310,Z310⟩,⟨Z1152,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1152,Z1152⟩,⟨Z1884,(zp false [3,33,39] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,14,21] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1254,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1254,Z1254⟩,⟨(R u56 Z2069 56),(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R Z3182 u64 64),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1447,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1447,Z1447⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1063 u29 29),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,6,39] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,27,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z336,(zp true [31,35] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1178,(zp true [21,26,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1956,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),Z1956,Z1956⟩,⟨(R Z2834 u120 120),(zp false [24,27,29] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,19,47] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u58 (R u26 Z1323 26) 58),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z941,(zp true [11,22,31] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u93 (R Z1517 u77 77) 93),(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨Z2329,(zp false [17,18,23] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [11,22] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1101,(zp true [14,41,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1781,(zp false [3,18,30] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2664,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1196,(zp true [21,38,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1996,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z1996,Z1996⟩,⟨(R (R u56 Z2864 56) u64 64),(zp false [27,39,51] [] 0 0 (by decide)),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1391,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z1391,Z1391⟩,⟨bk43.1.2.2.1.2.2,(zp false [6,17,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨Z990,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z990,Z990⟩,⟨Z1580,(zp false [17,23] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 41 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
