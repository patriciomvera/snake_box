import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s22430 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 26940786647049) (lf 864786794020339758) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 6124985642184786214924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1080992019110232232)) (node (node (lf 110510650499205) (lf 13087653934) (lf 110510650499205) (lf 110510650499205)) (node (lf 61027123585067) (lf 950350789967396872) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886822541) (lf 8707709960891962720276) (lf 130305886822541) (lf 130305886822541)) (lf 62129722695761)) (node (node (lf 1140973581) (lf 102264782405656) (lf 1140973581) (lf 1140973581)) (node (lf 2007205) (lf 950357388916310052) (lf 2007205) (lf 2007205)) (node (lf 134704470204565) (lf 1071950177184907306) (lf 134704470204565) (lf 134704470204565)) (lf 1126034063100707004)) (node (node (lf 12550627467) (lf 9371783745845017919518) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 1004417078730031164) (lf 69823350956087) (lf 69823350956087)) (lf 1892581) (lf 3522857))) (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7822284278442500816950) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 765688905688498188) (lf 48933166948361) (lf 48933166948361)) (lf 13429734148749317144652)) (node (node (lf 9597722763) (lf 16107724912) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 1004392886252634124) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 882795691481890852) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507124957392)) (node (node (lf 44533509398537) (lf 95660598984732) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642742935) (lf 1099000915631702052) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827015) (lf 1071960072789655600) (lf 1827015) (lf 1827015)) (lf 8121098305)) (node (node (lf 999903581552427150) (lf 7600842277067709333544) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691405495) (lf 1071972722945146948) (lf 106115691405495) (lf 106115691405495)) (lf 7852597349) (lf 3277107))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 109964048269376) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 8707709956493916209164) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826438094895)) (node (node (lf 112709673787525) (lf 86871082516496) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055115281) (lf 122605076348942) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535388905489) (lf 765703199339659302) (lf 44535388905489) (lf 44535388905489)) (lf 2007253)) (node (node (lf 10182981044251920580612) (lf 12482723868) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 67624059232307) (lf 93464058789930) (lf 67624059232307) (lf 67624059232307)) (node (lf 778315) (lf 8781532987974186729532) (lf 778315) (lf 778315)) (lf 3260685)) (node (node (lf 352291) (lf 8855392010868080934952) (lf 352291) (lf 352291)) (node (lf 105015642808479) (lf 8560027915313891016712) (lf 105015642808479) (lf 105015642808479)) (lf 16443547813) (lf 3547567))) (node (node (node (lf 10134610055) (lf 1335324) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 13691191372) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 8707709957593427836942) (lf 44535388872717) (lf 44535388872717)) (lf 140203773255855)) (node (node (lf 113809185431687) (lf 109960827043856) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920815357025861650) (lf 950357387842568212) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1080978823360118928) (lf 8560136018197622521894) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2056435)) (node (node (lf 12282224791) (lf 92369580261406) (lf 12282224791) (lf 12282224791)) (node (lf 1548349) (lf 122608163455024) (lf 1548349) (lf 1548349)) (lf 9224371956932425629850) (lf 3440927)) (node (node (lf 88859811084653856798556166) (lf 1144026463994478636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 532541) (lf 7231970428395444469768) (lf 532541) (lf 532541)) (lf 1908841) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388331929608) (lf 918829989548884014) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1630279) (lf 6272631652368769122316) (lf 1630279) (lf 1630279)) (lf 7449960523)) (node (node (lf 110512261177481) (lf 13087719478) (lf 110512261177481) (lf 110512261177481)) (node (lf 61027123585039) (lf 950357387037261832) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707800064226900869260) (lf 6936723459416915230756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584161873)) (node (node (lf 26939175854089) (lf 113259898847256) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 950363985986175012) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 7674692304856976687146) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523735103)) (node (node (lf 4093878293) (lf 109961766567966) (lf 4093878293) (lf 4093878293)) (node (lf 34638576148527) (lf 1062965523153518652) (lf 34638576148527) (lf 34638576148527)) (lf 1876131) (lf 3326251))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 112162400469046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 8560054939110678544396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16175177963)) (node (node (lf 11476787339) (lf 17047249022) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 122604942131212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125297862) (lf 1071946878650023972) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443662515)) (node (node (lf 114908697059465) (lf 360476) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499305) (lf 950357389050527782) (lf 1499305) (lf 1499305)) (node (lf 2023575) (lf 1098982770468175920) (lf 2023575) (lf 2023575)) (lf 3195139)) (node (node (lf 4362330141) (lf 100066832859176) (lf 4362330141) (lf 4362330141)) (node (lf 106115691372719) (lf 630578717843881992) (lf 106115691372719) (lf 106115691372719)) (lf 7315693605) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 113262583201856) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443753096) (lf 6272631653468280750094) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 110621361578709332299202606)) (node (node (lf 112159850864778) (lf 92368640737296) (lf 112159850864778) (lf 112159850864778)) (node (lf 35737416572945) (lf 950363984509779982) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858317001) (lf 801731996492890150) (lf 114912858317001) (lf 114912858317001)) (lf 8523800631)) (node (node (lf 117108257235077) (lf 13690830876) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558541550665754) (lf 950357389318963242) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810643) (lf 8707908141265799938108) (lf 1810643) (lf 1810643)) (lf 3293455)) (node (node (lf 1400995) (lf 139649252048936) (lf 1400995) (lf 1400995)) (node (lf 7084410014100092207262) (lf 8560036922513145774088) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7047274535) (lf 3260741))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (node (lf 34637904994347) (lf 139651802185806) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827885064449117683724) (lf 6272631656766815633428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9372022478413690945710)) (node (node (lf 96217938911371) (lf 9664659472) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308986035) (lf 950367283447365652) (lf 16308986035) (lf 16308986035)) (node (lf 696403) (lf 9002866883166711824422) (lf 696403) (lf 696403)) (lf 17114816747)) (node (node (lf 5972893705) (lf 6715398556030482104350) (lf 5972893705) (lf 5972893705)) (node (lf 35738221912093) (lf 127558314950704) (lf 35738221912093) (lf 35738221912093)) (lf 6241755165) (lf 3178789)) (node (node (lf 6715398561535624495238) (lf 983084) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 8781496930589865377800) (lf 565315) (lf 565315)) (lf 66527500509225) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 11342766217) (lf 11677925422) (lf 11342766217) (lf 11342766217)) (node (lf 13490512007) (lf 8560027917512914272268) (lf 13490512007) (lf 13490512007)) (lf 15906726059)) (node (node (lf 7379454313395251101828) (lf 12886237248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384971431) (lf 950367282642059272) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 7231889378995314442276) (lf 1695823) (lf 1695823)) (lf 132507192107241)) (node (node (lf 1140957193) (lf 139648178307096) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 1004417077119418404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777875) (lf 9002857878166480322602) (lf 1777875) (lf 1777875)) (lf 1148555360443678942)) (node (node (lf 2080563215) (lf 116558836432926) (lf 2080563215) (lf 2080563215)) (node (lf 69823216705583) (lf 1071979319478042684) (lf 69823216705583) (lf 69823216705583)) (lf 1892515) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1409392645) (lf 1409392645)) (node (lf 837765199679471754) (lf 1144014369366933558) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 128106595147913) (lf 855760899175481356) (lf 128106595147913) (lf 128106595147913)) (lf 132507057823949)) (node (node (lf 24740957921293) (lf 783705503086903312) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695688749) (lf 1062972117002059788) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092016033906830) (lf 7674692301558441803812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1675405039932162148)) (node (node (lf 114358941237388) (lf 864786790262095900) (lf 114358941237388) (lf 114358941237388)) (node (lf 1581225) (lf 950367284655325222) (lf 1581225) (lf 1581225)) (node (lf 8120901717) (lf 1044949469739221040) (lf 8120901717) (lf 8120901717)) (lf 3293443)) (node (node (lf 1946361873) (lf 7600923341861002149928) (lf 1946361873) (lf 1946361873)) (node (lf 140200686117039) (lf 6936615357632695353352) (lf 140200686117039) (lf 140200686117039)) (lf 15906709733) (lf 3359035))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 139650862661696) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181295691) (lf 8707610878401625505806) (lf 7181295691) (lf 7181295691)) (lf 132507192058063)) (node (node (lf 25840603766799) (lf 7600842263873569800208) (lf 25840603766799) (lf 25840603766799)) (node (lf 91882494649641645491191848) (lf 1071972719321268238) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912858284177) (lf 936839987327270950) (lf 114912858284177) (lf 114912858284177)) (lf 17114783927)) (node (node (lf 3691192343) (lf 14227767324) (lf 3691192343) (lf 3691192343)) (node (lf 105015911276715) (lf 1004407181917274154) (lf 105015911276715) (lf 105015911276715)) (lf 2056415) (lf 3375385)) (node (node (lf 10773348921001831055364) (lf 837769590141796396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9371810785588483047582) (lf 7674611221371986198536) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16577798375) (lf 3408201))) (node (node (node (lf 40134926082057) (lf 13087604776) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189316623) (lf 16107110512) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323595) (lf 747678905225494548) (lf 130306155323595) (lf 130306155323595)) (lf 62129856946257)) (node (node (lf 113811198828687) (lf 10200776728) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466533) (lf 950350791846445092) (lf 1466533) (lf 1466533)) (node (lf 1728659) (lf 8781713119864653971494) (lf 1728659) (lf 1728659)) (lf 16846332141)) (node (node (lf 14563877001) (lf 783713204634501150) (lf 14563877001) (lf 14563877001)) (node (lf 1581245) (lf 950362887414054962) (lf 1581245) (lf 1581245)) (lf 1040479) (lf 3309861)) (node (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 8560226073697495678984) (lf 1663171) (lf 1663171)) (lf 132506789404873) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 7084387493895012302902) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 747674507178983436) (lf 1646665) (lf 1646665)) (lf 15772246187)) (node (node (lf 1138699) (lf 13423370312) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 1071972718918615048) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 8781415881189735350308) (lf 61028197556295) (lf 61028197556295)) (lf 1085498367919587536)) (node (node (lf 5435957261) (lf 783718697226534940) (lf 5435957261) (lf 5435957261)) (node (lf 12282388647) (lf 1062972118612672548) (lf 12282388647) (lf 12282388647)) (node (lf 1777815) (lf 882808885621522480) (lf 1777815) (lf 1777815)) (lf 9408965512754617893054)) (node (node (lf 105014031999119) (lf 139648580960286) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672799) (lf 1062972120357503038) (lf 69823216672799) (lf 69823216672799)) (lf 1597603) (lf 3326257))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 7822320309438543102010) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107668971721) (lf 1098955282677366796) (lf 128107668971721) (lf 128107668971721)) (lf 1957999)) (node (node (lf 80999653353768227677749252) (lf 79172890492944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622097) (lf 950350790370050062) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523155985) (lf 9002857874867945439268) (lf 44535523155985) (lf 44535523155985)) (lf 16443662549)) (node (node (lf 7748434236364146507923) (lf 837769590141796380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565331456152) (lf 1062965521677123622) (lf 105565331456152) (lf 105565331456152)) (node (lf 14564368585) (lf 8781505966376422457404) (lf 14564368585) (lf 14564368585)) (lf 3178761)) (node (node (lf 1297071879068286992) (lf 109962437656616) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 140200551866551) (lf 6125057697579801018376) (lf 140200551866551) (lf 140200551866551)) (lf 16443613413) (lf 3277117))) (node (node (node (lf 2617368583) (lf 13087408144) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 13422755912) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 1044913185855242254) (lf 13893197963) (lf 13893197963)) (lf 132507191861423)) (node (node (lf 81605370723237347941498886) (lf 102264245534736) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91882494649641645356941328) (lf 950350790772703252) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132505178579089) (lf 6936777503711955402790) (lf 132505178579089) (lf 132505178579089)) (lf 8121032793)) (node (node (lf 10268893319) (lf 6420223629252828135454) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029098) (lf 1071979318270083114) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1728667) (lf 3375389)) (node (node (lf 1368103) (lf 12885426220) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 936823494652854280) (lf 4362592305) (lf 4362592305)) (lf 16040911015) (lf 3375437))) (node (node (node (lf 92918464454791) (lf 131948912074796) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026184060943) (lf 950337595827666952) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 6936741465019331723284) (lf 114912724033677) (lf 114912724033677)) (lf 62129856913457)) (node (node (lf 7600842271574581174410) (lf 92369177608216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1548453) (lf 90165523906596) (lf 1548453) (lf 1548453)) (node (lf 64327135043605) (lf 882798990016774186) (lf 64327135043605) (lf 64327135043605)) (lf 137455329968348)) (node (node (lf 10671579283) (lf 100066161770526) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 1098994319501459506) (lf 35738356244511) (lf 35738356244511)) (lf 1826975) (lf 3227943)) (node (node (lf 57727112241189) (lf 837765196256067630) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 6124958620587021942796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789159081) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 9371810776238875213870) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 6272559594774731063308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1080992018976014504)) (node (node (lf 110511187370117) (lf 1080959579020197934) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026049810447) (lf 1004393985495842824) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629901) (lf 8781505944386189901844) (lf 130306960629901) (lf 130306960629901)) (lf 62129722695729)) (node (node (lf 26939175854093) (lf 105563317338136) (lf 26939175854093) (lf 26939175854093)) (node (lf 2007189) (lf 846766895469658148) (lf 2007189) (lf 2007189)) (node (lf 9003002018649834406084) (lf 1098971775351783466) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134156258083004)) (node (node (lf 837756402512576650) (lf 105563719991326) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356146207) (lf 1044951124644003900) (lf 35738356146207) (lf 35738356146207)) (lf 1925349) (lf 3162411))) (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 105565330604086) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259970569) (lf 6567806579146423091212) (lf 57729259970569) (lf 57729259970569)) (lf 13429734148749317144620)) (node (node (lf 10403029131) (lf 1335416) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 950352989259120652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 936838887815643172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132506990739664)) (node (node (lf 5436219409) (lf 100059182366748) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 950352991003951142) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826967) (lf 1098981670956531760) (lf 1826967) (lf 1826967)) (lf 211114286514240)) (node (node (lf 8191210140077751713934) (lf 95668786282536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405487) (lf 1099005866588143720) (lf 106115691405487) (lf 106115691405487)) (lf 7047258181) (lf 3309875))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 8855337980866691924032) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560226109437932765320) (lf 8781496932788888633356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 110621361578709332567834670)) (node (node (lf 79174300680324) (lf 6420223621556246741008) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695672361) (lf 950357387439915022) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843385361) (lf 6936741474914936373286) (lf 62127843385361) (lf 62127843385361)) (lf 2023543)) (node (node (lf 10182981046450943836164) (lf 12885426204) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576115755) (lf 116009885630506) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 8560226102284798001212) (lf 680011) (lf 680011)) (lf 3293453)) (node (node (lf 417827) (lf 954855488033030184) (lf 417827) (lf 417827)) (node (lf 140200551833775) (lf 747672308155727880) (lf 140200551833775) (lf 140200551833775)) (lf 15369543845) (lf 3178821))) (node (node (node (lf 11208351879) (lf 1597468) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 139651667968076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 8781496933888400261134) (lf 59928551661581) (lf 59928551661581)) (lf 9372026984762366017742)) (node (node (lf 96217938927759) (lf 112159850332176) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550856883) (lf 950362885400789012) (lf 12550856883) (lf 12550856883)) (node (lf 1080978823360086160) (lf 8707709970787567370278) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2056427)) (node (node (lf 1253401) (lf 9371702681051725103134) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 122608297689136) (lf 35738222026797) (lf 35738222026797)) (lf 1810525) (lf 3473695)) (node (node (lf 127005338443943) (lf 13825065004) (lf 127005338443943) (lf 127005338443943)) (node (lf 532529) (lf 7674692286165279014920) (lf 532529) (lf 532529)) (lf 66528037642341) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 113261375242286) (lf 11342766245) (lf 11342766245)) (node (lf 5302198343) (lf 738667307924226060) (lf 5302198343) (lf 5302198343)) (lf 7449960491)) (node (node (lf 110512261243017) (lf 107214598504502) (lf 110512261243017) (lf 110512261243017)) (node (lf 91277957943850287122169870) (lf 950362884595482632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 8560036937906308562980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584161841)) (node (node (lf 44531361898505) (lf 116558433779736) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638307680295) (lf 1004407181514620964) (lf 34638307680295) (lf 34638307680295)) (node (lf 680007) (lf 8560136020396645777450) (lf 680007) (lf 680007)) (lf 115457101795695841518534718)) (node (node (lf 4093878285) (lf 112160789856286) (lf 4093878285) (lf 4093878285)) (node (lf 34638576148511) (lf 1062952873400983612) (lf 34638576148511) (lf 34638576148511)) (lf 1925351) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649227) (lf 131953610063926) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135754527527676485877768) (lf 8707628891700623392780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507057873101)) (node (node (lf 11476885643) (lf 139651063988344) (lf 11476885643) (lf 11476885643)) (node (lf 26941189365801) (lf 950362884863918092) (lf 26941189365801) (lf 26941189365801)) (node (lf 8191291231262545068174) (lf 1098968476816900132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9224480056519836713138)) (node (node (lf 114908697043081) (lf 139646432804892) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499289) (lf 950362886608748582) (lf 1499289) (lf 1499289)) (node (lf 9076798002143725928598) (lf 936856480001851440) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3219847)) (node (node (lf 2080579601) (lf 9371765736944066543656) (lf 2080579601) (lf 2080579601)) (node (lf 106115691372703) (lf 6936606350433440595976) (lf 106115691372703) (lf 106115691372703)) (lf 7852564549) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723179) (lf 116561118134336) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 738668407435853838) (lf 1663051) (lf 1663051)) (lf 140203907735787)) (node (node (lf 112159649513604) (lf 8855193839290336739344) (lf 112159649513604) (lf 112159649513604)) (node (lf 62126769446953) (lf 950367283044712462) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595533) (lf 846767993437683750) (lf 132505178595533) (lf 132505178595533)) (lf 17114783987)) (node (node (lf 14295441557) (lf 1080976068271767580) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550600218) (lf 950362886877184042) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810635) (lf 8781695117560772362300) (lf 1810635) (lf 1810635)) (lf 3227925)) (node (node (lf 1466531) (lf 1080956277599633448) (lf 1466531) (lf 1466531)) (node (lf 9371810785588751548590) (lf 765686706665242632) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 7449927751) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 107212987891742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 131955623329876) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 738671705970737172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1974385)) (node (node (lf 113810124955787) (lf 139647641436176) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213631667) (lf 1044951121959649300) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 7674728331454972461094) (lf 1745107) (lf 1745107)) (lf 17114816699)) (node (node (lf 10330573011789929414664) (lf 6862972508620426952734) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11658630518499585654812) (lf 129757338239024) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 1810645) (lf 3195173)) (node (node (lf 8486322024707362447522) (lf 17046683692) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 7674701293364533772296) (lf 614467) (lf 614467)) (lf 108807751488355205487820840) (lf 3490127)))) (node (node (node (node (lf 1597573) (lf 3260771) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 139649654702126) (lf 15637749927) (lf 15637749927)) (node (lf 15503843527) (lf 8707601870102859120652) (lf 15503843527) (lf 15503843527)) (lf 16846282987)) (node (node (lf 7379454317793297612932) (lf 13087801408) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015105904783) (lf 1044951121154342920) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523139599) (lf 7674611236765148987428) (lf 44535523139599) (lf 44535523139599)) (lf 132507192107217)) (node (node (lf 26939175837705) (lf 86864371630108) (lf 26939175837705) (lf 26939175837705)) (node (lf 65425170161703) (lf 1044951123033391140) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827033) (lf 855781789896425520) (lf 1827033) (lf 1827033)) (lf 1148555360443547838)) (node (node (lf 4228112399) (lf 9371900839435329765406) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705567) (lf 1098994320172548156) (lf 69823216705567) (lf 69823216705567)) (lf 1990891) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 1053944579064422562) (lf 7822284280641524072506) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 128107132035269) (lf 882782497342357516) (lf 128107132035269) (lf 128107132035269)) (lf 16175177933)) (node (node (lf 42333143965709) (lf 864770297587531792) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416622121) (lf 950340894765252622) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 8560136017098110894116) (lf 1712209) (lf 1712209)) (lf 13724918087124272316500)) (node (node (lf 114358941237384) (lf 11677319196) (lf 114358941237384) (lf 114358941237384)) (node (lf 1581209) (lf 950373881725190182) (lf 1581209) (lf 1581209)) (node (lf 5973385241) (lf 7231970451485188653106) (lf 5973385241) (lf 5973385241)) (lf 3318163)) (node (node (lf 4362313753) (lf 105564391079976) (lf 4362313753) (lf 4362313753)) (node (lf 140200686117023) (lf 7674485120582419595272) (lf 140200686117023) (lf 140200686117023)) (lf 16443580645) (lf 3391803))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 1080969471739166784) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893214411) (lf 765690005200125966) (lf 13893214411) (lf 13893214411)) (lf 132507192058031)) (node (node (lf 43432789811215) (lf 95667175669776) (lf 43432789811215) (lf 43432789811215)) (node (lf 91882494582086001678942224) (lf 1098994317085540366) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595473) (lf 1044926379994775590) (lf 132505178595473) (lf 132505178595473)) (lf 8121147509)) (node (node (lf 3691241495) (lf 16107044892) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 950367284923760682) (lf 105015911211163) (lf 105015911211163)) (lf 1826971) (lf 3408153)) (node (node (lf 10773348923200854310916) (lf 12214255660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9371806279240076607646) (lf 8781415865796572561416) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15638257863) (lf 3424585))) (node (node (node (lf 79790579942186610048679940) (lf 107213658980392) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026184060967) (lf 139654083887216) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082829) (lf 6936723450620822208532) (lf 114912724082829) (lf 114912724082829)) (lf 62129856946225)) (node (node (lf 6420178585566483398790) (lf 6862900447727854010392) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466517) (lf 1004393987374891044) (lf 1466517) (lf 1466517)) (node (lf 1744981) (lf 801734195516145706) (lf 1744981) (lf 1744981)) (lf 16846266557)) (node (node (lf 972861642219094152) (lf 9371729702649489375262) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 1004407182454145074) (lf 1564735) (lf 1564735)) (lf 778271) (lf 3326245)) (node (node (lf 1384489) (lf 819750797746552878) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 8707800026287440527368) (lf 1613893) (lf 1613893)) (lf 132506789404841) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 102266795671606) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 6936723446222775697420) (lf 40136939708425) (lf 40136939708425)) (lf 9224444023324234301610)) (node (node (lf 1006739467) (lf 13691805772) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746023) (lf 1098994316682887176) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 801730896981262372) (lf 61028197556239) (lf 61028197556239)) (lf 132507124990184)) (node (node (lf 44533509398541) (lf 864783491727163420) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819292327) (lf 1071972720797663268) (lf 12819292327) (lf 12819292327)) (node (lf 1728711) (lf 936852081955274800) (lf 1728711) (lf 1728711)) (lf 8523817073)) (node (node (lf 999886538786652302) (lf 11274649640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216607263) (lf 1099000917376532542) (lf 69823216607263) (lf 69823216607263)) (lf 8929278100447367282850) (lf 3162419))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 131953878499386) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 7231970430594467725324) (lf 128107132035209) (lf 128107132035209)) (lf 69826572574799)) (node (node (lf 81000834017446539126980612) (lf 1143993478645252112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446959) (lf 1004393985898496014) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 8707718976887310499876) (lf 62127843434569) (lf 62127843434569)) (lf 2007283)) (node (node (lf 1220629) (lf 864791188308672540) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1071972720931880998) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 7674728343549600366652) (lf 14564368537) (lf 14564368537)) (lf 3293449)) (node (node (lf 1297071878934036496) (lf 112161460944936) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 105015911243935) (lf 6272631650169745866760) (lf 105015911243935) (lf 105015911243935)) (lf 15906676933) (lf 3309885))) (node (node (node (lf 9597689991) (lf 10939990040) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 139651399532616) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634004080183119200394) (lf 7231970431693979353102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773485231)) (node (node (lf 87420906365067) (lf 105562780467216) (lf 87420906365067) (lf 87420906365067)) (node (lf 63225878470707) (lf 1004393986301149204) (lf 63225878470707) (lf 63225878470707)) (node (lf 132505178546321) (lf 7010609516003201613862) (lf 132505178546321) (lf 132505178546321)) (lf 13872496543863466164312)) (node (node (lf 12282175639) (lf 6715371534432717832222) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029082) (lf 1098994318964588586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2056395) (lf 3391773)) (node (node (lf 30239724216359) (lf 13422362668) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592305) (lf 1044909887320358920) (lf 4362592305) (lf 4362592305)) (lf 16577781927) (lf 3391821))) (node (node (node (lf 110510650499207) (lf 11677319203) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637770743847) (lf 950340894362599432) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960662733) (lf 846758097833033748) (lf 130306960662733) (lf 130306960662733)) (lf 7584211025)) (node (node (lf 7600842271574581174406) (lf 10200907800) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1548437) (lf 116009482977316) (lf 1548437) (lf 1548437)) (node (lf 102762974726248130400632900) (lf 936842186350526506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 137455329968316)) (node (node (lf 10671579275) (lf 9371765731446508404766) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956091) (lf 950363987596787772) (lf 69823350956091) (lf 69823350956091)) (lf 876647) (lf 3260711)) (node (node (lf 26940786663433) (lf 9371783754641110941742) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 6936615359831718608908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1080992019110461640) (lf 3408215))))) (node (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (node (lf 57727112224777) (lf 109962840309806) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 666609713886167052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1925227)) (node (node (lf 92919001391241) (lf 107214061633582) (lf 92919001391241) (lf 92919001391241)) (node (lf 61027123585063) (lf 950352988990685192) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898132676) (lf 6272640672762163413028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584194641)) (node (node (lf 44531361898509) (lf 109961363914776) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443023509) (lf 950362886474530852) (lf 16443023509) (lf 16443023509)) (node (lf 9003002018649834406036) (lf 7010609518202224869418) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087)) (node (node (lf 4093878299) (lf 9371810767442782191646) (lf 4093878299) (lf 4093878299)) (node (lf 69823350956079) (lf 1044957721713770556) (lf 69823350956079) (lf 69823350956079)) (lf 1990885) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 9371810780636921724982) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874249) (lf 6936741460621285212172) (lf 57729796874249) (lf 57729796874249)) (lf 110016382146554406048989228)) (node (node (lf 11476770955) (lf 1597560) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 1004396184787566604) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405666967751) (lf 1044925280483147812) (lf 131405666967751) (lf 131405666967751)) (lf 7852679219)) (node (node (lf 79724190736521) (lf 112155286667292) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1004396186532397094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023623) (lf 882809985133166640) (lf 2023623) (lf 2023623)) (lf 3162371)) (node (node (lf 2080612377) (lf 9371729708147047514152) (lf 2080612377) (lf 2080612377)) (node (lf 106115691405471) (lf 1099008065611399276) (lf 106115691405471) (lf 106115691405471)) (lf 7047258149) (lf 3326259))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 112163071557696) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 9002857861673805905932) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 110620845065368920025317422)) (node (node (lf 918813498284261508) (lf 7084306408210998558736) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416605713) (lf 950362884998135822) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901283135817486237712) (lf 7010528451209908797478) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523817079)) (node (node (lf 10268876947) (lf 1080969471201902620) (lf 10268876947) (lf 10268876947)) (node (lf 34638576115739) (lf 93464864096298) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608356753915930) (lf 8707800054874742849596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326221)) (node (node (lf 1351843) (lf 131952670539816) (lf 1351843) (lf 1351843)) (node (lf 140200551833759) (lf 6936723444023752441864) (lf 140200551833759) (lf 140200551833759)) (lf 1892455) (lf 3195205))) (node (node (node (lf 13355835527) (lf 878307491057238046) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 131955220676686) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 8781713106670514438158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9372026984762366017710)) (node (node (lf 113810124972175) (lf 116557896908816) (lf 113810124972175) (lf 113810124972175)) (node (lf 16308953267) (lf 950363984912433172) (lf 16308953267) (lf 16308953267)) (node (lf 1080978823225868432) (lf 8781496947082539794470) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2056379)) (node (node (lf 1677910025) (lf 918821190502809630) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026781) (lf 116012436029488) (lf 35738222026781) (lf 35738222026781)) (lf 6241820749) (lf 3277089)) (node (node (lf 127005875364007) (lf 14227767340) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575613) (lf 8560136001704948105224) (lf 12953575613) (lf 12953575613)) (lf 66528037642313) (lf 3408207)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 116559910174766) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 6936714439023520940044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040960235)) (node (node (lf 6198790635083801870468) (lf 13087752250) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015105904807) (lf 950363984107126792) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854107422429315212) (lf 765702099828031524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7583965233)) (node (node (lf 3288473615) (lf 131951596797976) (lf 3288473615) (lf 3288473615)) (node (lf 34638307680279) (lf 950367284521107492) (lf 34638307680279) (lf 34638307680279)) (node (lf 974919) (lf 8707709972986590625834) (lf 974919) (lf 974919)) (lf 140204578824383)) (node (node (lf 33537050976269) (lf 113260301500446) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 1062972120223285308) (lf 69823216705591) (lf 69823216705591)) (lf 1990887) (lf 3506477))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 12214796342) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135754527527676485861384) (lf 9002776796880513089548) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726093)) (node (node (lf 13624500363) (lf 83572547584016) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622125) (lf 1004406080392364044) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297806) (lf 7010609514903689986084) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007157)) (node (node (lf 79724123619464) (lf 819750793317302300) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953510057) (lf 1004406082137194534) (lf 12953510057) (lf 12953510057)) (node (lf 1777753) (lf 1044942872669356080) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 4362330137) (lf 102265856147496) (lf 4362330137) (lf 4362330137)) (node (lf 140200686117047) (lf 7674476113383164837896) (lf 140200686117047) (lf 140200686117047)) (lf 7852564517) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 131954281152576) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 6936714440123032567822) (lf 5302231115) (lf 5302231115)) (lf 132507192090799)) (node (node (lf 112159850864772) (lf 9664036880) (lf 112159850864772) (lf 112159850864772)) (node (lf 62126769446929) (lf 1044951121556996110) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858316945) (lf 855775192826642470) (lf 114912858316945) (lf 114912858316945)) (lf 16577880247)) (node (node (lf 14295408773) (lf 13825064988) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559979) (lf 1004406082405629994) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056413) (lf 8781713131959281877052) (lf 2056413) (lf 2056413)) (lf 3277077)) (node (node (lf 10773096719422698307588) (lf 837765192095219756) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9371810785588751548574) (lf 6936741458422261956616) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7449927719) (lf 3293511))) (node (node (node (lf 1122313) (lf 783718705078321192) (lf 1122313) (lf 1122313)) (node (lf 61026184060971) (lf 14228062292) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939107644646129676) (lf 6936714443421567451156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129856946281)) (node (node (lf 96217938911367) (lf 1080943083460100112) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929061901273685835922) (lf 1044957719029415956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 8560226090190170095654) (lf 1728707) (lf 1728707)) (lf 16846315707)) (node (node (lf 10268893321) (lf 7084333437505344225310) (lf 10268893321) (lf 10268893321)) (node (lf 12953559227) (lf 130856849883184) (lf 12953559227) (lf 12953559227)) (lf 1810637) (lf 3227941)) (node (node (lf 8486285992611741450374) (lf 6863008546213539004462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 8781505937789120135176) (lf 1614019) (lf 1614019)) (lf 108807456308923179341512744) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 1080959576134516782) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 9002749775282748817420) (lf 13893165191) (lf 13893165191)) (lf 16040943787)) (node (node (lf 7379454317793767399558) (lf 1080971125838446656) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458746027) (lf 1044957718224109576) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523106831) (lf 8560054952304818077732) (lf 44535523106831) (lf 44535523106831)) (lf 132507192074449)) (node (node (lf 44531361882121) (lf 864777994168942620) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544503578646) (lf 1044957720103157796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777863) (lf 882803388063301680) (lf 1777863) (lf 1777863)) (lf 1148555359906676926)) (node (node (lf 86441664369572064459407374) (lf 131951999451166) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638307647519) (lf 1044951124778221630) (lf 34638307647519) (lf 34638307647519)) (lf 1925315) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 105565599039546) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912455598217) (lf 1044912086343614476) (lf 114912455598217) (lf 114912455598217)) (lf 15906676941)) (node (node (lf 42334217707533) (lf 9663905808) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189333009) (lf 950349690858405902) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523156041) (lf 8707709969688055742500) (lf 44535523156041) (lf 44535523156041)) (lf 1675403390463279188)) (node (node (lf 114358941221000) (lf 1080959575597105180) (lf 114358941221000) (lf 114358941221000)) (node (lf 1384601) (lf 1044951123167608870) (lf 1384601) (lf 1384601)) (node (lf 8120901705) (lf 7231979464182001549372) (lf 8120901705) (lf 8120901705)) (lf 3350935)) (node (node (lf 4362313745) (lf 8855301938875533361192) (lf 4362313745) (lf 4362313745)) (node (lf 105015911309487) (lf 8559928836122088685576) (lf 105015911309487) (lf 105015911309487)) (lf 15638241477) (lf 3506491))) (node (node (node (lf 2617319431) (lf 3277185) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350157) (lf 113263120072776) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772262603) (lf 6936741461720796839950) (lf 15772262603) (lf 15772262603)) (lf 140203907735759)) (node (node (lf 43433863667727) (lf 783705508053106704) (lf 43433863667727) (lf 43433863667727)) (node (lf 91882494649641645491191824) (lf 950349691261059092) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178579145) (lf 1071947978161651750) (lf 132505178579145) (lf 132505178579145)) (lf 8121147497)) (node (node (lf 10268893331) (lf 983068) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610987) (lf 1044951123436044330) (lf 138001528610987) (lf 138001528610987)) (lf 1728715) (lf 3424537)) (node (node (lf 11342749829) (lf 918836583665713196) (lf 11342749829) (lf 11342749829)) (node (lf 1581121) (lf 846751500763267080) (lf 1581121) (lf 1581121)) (lf 15638257831) (lf 3457353))) (node (node (node (lf 79791760605864921497911300) (lf 1335340) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34637904994319) (lf 17046683768) (lf 34637904994319) (lf 34637904994319)) (node (lf 130305886871693) (lf 7674593213570546450452) (lf 130305886871693) (lf 130305886871693)) (lf 7584211049)) (node (node (lf 7600770206283894702214) (lf 86871619387416) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 2007219) (lf 950352990869733412) (lf 2007219) (lf 2007219)) (node (lf 64327403610133) (lf 846770192460939306) (lf 64327403610133) (lf 64327403610133)) (lf 16443613405)) (node (node (lf 3959660571) (lf 6863008537417445982238) (lf 3959660571) (lf 3959660571)) (node (lf 35738356244535) (lf 1044951123972915250) (lf 35738356244535) (lf 35738356244535)) (lf 1827023) (lf 3162407)) (node (node (lf 26940786663461) (lf 7084387489496965791790) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 8781587002582412951560) (lf 46734412161093) (lf 46734412161093)) (lf 132506789388489) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3260777) (lf 1204363) (lf 1204363)) (node (lf 15637749897) (lf 837769594302578742) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874309) (lf 8560036924712169029644) (lf 57729796874309) (lf 57729796874309)) (lf 1941613)) (node (node (lf 2885787659) (lf 13826023502) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 1004380791624548364) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 846766893926055972) (lf 61028197523471) (lf 61028197523471)) (lf 1085498367919587536)) (node (node (lf 3288473609) (lf 11274616860) (lf 3288473609) (lf 3288473609)) (node (lf 12282290327) (lf 1071979317867429924) (lf 12282290327) (lf 12282290327)) (node (lf 2023635) (lf 1044938474622779440) (lf 2023635) (lf 2023635)) (lf 8523817025)) (node (node (lf 999903581552459926) (lf 6715398561528040243240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96114251527134608856891438) (lf 1044951125180874820) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 1876069) (lf 3195187))) (node (node (node (lf 9463472261) (lf 3342709) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350187) (lf 12483231802) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668906121) (lf 7674692288364302270476) (lf 128107668906121) (lf 128107668906121)) (lf 62129856700463)) (node (node (lf 81000834017453136398098436) (lf 6198817656675055681552) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62125695688721) (lf 950352989393338382) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523123217) (lf 8707745998485074772004) (lf 44535523123217) (lf 44535523123217)) (lf 16443547861)) (node (node (lf 46731190542357) (lf 12214255644) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638710399027) (lf 1098994318696153126) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 8560172059089269456956) (lf 14564270233) (lf 14564270233)) (lf 3195149)) (node (node (lf 303139) (lf 113260972589096) (lf 303139) (lf 303139)) (node (lf 140200551866543) (lf 738665108900970504) (lf 140200551866543) (lf 140200551866543)) (lf 15906676901) (lf 3277119))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 116561923440716) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 7674692289463813898254) (lf 1679437) (lf 1679437)) (lf 140203773452495)) (node (node (lf 96216999387275) (lf 8855301925681393827856) (lf 96216999387275) (lf 96216999387275)) (node (lf 11289668611578869858322) (lf 950352989795991572) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080978823360118984) (lf 7231970444888118886438) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8523833403)) (node (node (lf 10671546515) (lf 7084306415907579953182) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150619963546) (lf 122607492284464) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1663131) (lf 3440925)) (node (node (lf 56628540203047) (lf 954875276826345516) (lf 56628540203047) (lf 56628540203047)) (node (lf 532543) (lf 1071931485487235080) (lf 532543) (lf 532543)) (lf 15503777959) (lf 3440973))) (node (node (node (lf 84122371432581) (lf 11678277678) (lf 84122371432581) (lf 84122371432581)) (node (lf 25841409253391) (lf 950349690455752712) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301325) (lf 855765297221992468) (lf 121510062301325) (lf 121510062301325)) (lf 7584210993)) (node (node (lf 7600842271574514024582) (lf 95667712540696) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2007229) (lf 90166329212964) (lf 2007229) (lf 2007229)) (node (lf 102762089264516544363790356) (lf 1044928579018031146) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 137455329837244)) (node (node (lf 12550660251) (lf 7084387480700872769566) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211759) (lf 1004407183125233724) (lf 35738356211759) (lf 35738356211759)) (lf 942187) (lf 3309863)) (node (node (lf 57727649128487) (lf 105564793733166) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 8781289767206029213708) (lf 125908377247941) (lf 125908377247941)) (lf 1080992019110461608) (lf 3424599))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 112161863598126) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 6936642381429482881036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449976939)) (node (node (lf 110511187435657) (lf 878307492667850806) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 122604673695752) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 747687701318516772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584194609)) (node (node (lf 1140973577) (lf 112160387203096) (lf 1140973577) (lf 1140973577)) (node (lf 1098981675118133396) (lf 1004406082002976804) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9002984002601856041108) (lf 7231970447087142141994) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523800687)) (node (node (lf 1946329101) (lf 7822320294045380313118) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956063) (lf 1062952873400885308) (lf 69823350956063) (lf 69823350956063)) (lf 1876163) (lf 3244331))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622626) (lf 109963377180726) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485877828) (lf 7231889365801174908940) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13429734148748914294828)) (node (node (lf 13624254603) (lf 17046986878) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 116007872364556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405666967695) (lf 1062939679261065252) (lf 131405666967695) (lf 131405666967695)) (lf 16577896691)) (node (node (lf 114908697059469) (lf 116553870049308) (lf 114908697059469) (lf 114908697059469)) (node (lf 1581239) (lf 122606686961702) (lf 1581239) (lf 1581239)) (node (lf 1630359) (lf 1062953972912341040) (lf 1630359) (lf 1630359)) (lf 3187075)) (node (node (lf 2080612369) (lf 7600878305864728363048) (lf 2080612369) (lf 2080612369)) (node (lf 140200686117051) (lf 6124949611188743929864) (lf 140200686117051) (lf 140200686117051)) (lf 7315693637) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 8855355995265201438784) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 7674728317161321299980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 110621361578709332567638062)) (node (node (lf 918813498284261508) (lf 7600815242275805528080) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695672337) (lf 1004406080526581774) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226540187664) (lf 7231889380094826070054) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8121147447)) (node (node (lf 10268876933) (lf 13422362652) (lf 10268876933) (lf 10268876933)) (node (lf 67624193450035) (lf 122606955397162) (lf 67624193450035) (lf 67624193450035)) (node (lf 1827037) (lf 8781587031169715273788) (lf 1827037) (lf 1827037)) (lf 3162383)) (node (node (lf 1368227) (lf 11275272232) (lf 1368227) (lf 1368227)) (node (lf 140200551768223) (lf 7674593206973476683784) (lf 140200551768223) (lf 140200551768223)) (lf 7449944167) (lf 3227973))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 13825409102) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 6125057704176870785044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8855513644349823500462)) (node (node (lf 113811198713999) (lf 131951059927056) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550824083) (lf 1004407180440879124) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 9002857875967457067046) (lf 1728595) (lf 1728595)) (lf 17114816755)) (node (node (lf 1677893641) (lf 10603560990) (lf 1677893641) (lf 1677893641)) (node (lf 33539064438813) (lf 122609505796144) (lf 33539064438813) (lf 33539064438813)) (lf 6241820701) (lf 3293473)) (node (node (lf 127005338427527) (lf 16107044908) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953567420) (lf 8707709954294892953608) (lf 12953567420) (lf 12953567420)) (lf 66528037642281) (lf 3440975)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 131953073193006) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 7231862344203410636812) (lf 13893181639) (lf 13893181639)) (lf 15906726091)) (node (node (lf 7379382255801213173892) (lf 12885426211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218744414351) (lf 1004407179635572744) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 6936741473815424745508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 111225344864161882050265136)) (node (node (lf 44533509398543) (lf 10201530392) (lf 44533509398543) (lf 44533509398543)) (node (lf 65425170161715) (lf 950373881590972452) (lf 65425170161715) (lf 65425170161715)) (node (lf 103367511432038938879508502) (lf 8781496949281563050026) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 140204310388927)) (node (node (lf 85837127663780156267462668) (lf 9371873817837565493278) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638576082975) (lf 1071972722408276028) (lf 34638576082975) (lf 34638576082975)) (lf 1892547) (lf 3506479))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 129204361715851) (lf 139650191573046) (lf 129204361715851) (lf 129204361715851)) (node (lf 128107132035271) (lf 846753699786522636) (lf 128107132035271) (lf 128107132035271)) (lf 16175177957)) (node (node (lf 1155085) (lf 756683904920027152) (lf 1155085) (lf 1155085)) (node (lf 26941189365777) (lf 1004407179904008204) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092566125265038) (lf 7231970443788607258660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528306159701)) (node (node (lf 936828446616682632) (lf 837765192095219740) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953510041) (lf 950363986120392742) (lf 12953510041) (lf 12953510041)) (node (lf 5973385289) (lf 1062957271447273520) (lf 5973385289) (lf 5973385289)) (lf 3285391)) (node (node (lf 4362330129) (lf 7527136365566029725736) (lf 4362330129) (lf 4362330129)) (node (lf 106115691307167) (lf 8559919828922833928200) (lf 106115691307167) (lf 106115691307167)) (lf 6778560549) (lf 3522871))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 12885884992) (lf 33538393350181) (lf 33538393350181)) (node (lf 7181279307) (lf 6936723447322287325198) (lf 7181279307) (lf 7181279307)) (lf 140203907735783)) (node (node (lf 1171471) (lf 7084333429808762830864) (lf 1171471) (lf 1171471)) (node (lf 91880723694654925561987088) (lf 1062972117136277518) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178595529) (lf 882796790993518630) (lf 132505178595529) (lf 132505178595529)) (lf 17114783975)) (node (node (lf 954846693886673028) (lf 1080977167783411740) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648939) (lf 950363986388828202) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 9003074060844199149628) (lf 1810587) (lf 1810587)) (lf 3293461)) (node (node (lf 88255274378863047984037892) (lf 11677319212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9371810785588751483038) (lf 7010528434717234380808) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16040927463) (lf 3375433))) (node (node (node (lf 40134926016521) (lf 11275624488) (lf 40134926016521) (lf 40134926016521)) (node (lf 34637904994343) (lf 139652204838996) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114897932) (lf 6272640663966070390804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7584211053)) (node (node (lf 113810124955783) (lf 83565836730392) (lf 113810124955783) (lf 113810124955783)) (node (lf 1548467) (lf 1062965520469164052) (lf 1548467) (lf 1548467)) (node (lf 1990867) (lf 9002947947960004640806) (lf 1990867) (lf 1990867)) (lf 16846250171)) (node (node (lf 10268876937) (lf 95668115193886) (lf 10268876937) (lf 10268876937)) (node (lf 1548475) (lf 134155384815664) (lf 1548475) (lf 1548475)) (lf 778319) (lf 3260709)) (node (node (lf 8486322021408760414342) (lf 7084369475098456277038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 7674728314962298044424) (lf 1630403) (lf 1630403)) (lf 108807751456828358694338600) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 9372026949020989390894) (lf 11342749833) (lf 11342749833)) (node (lf 8486430125394151096454) (lf 6272640659568023879692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846250155)) (node (node (lf 7379454317793767399556) (lf 1144021520621748288) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384971407) (lf 1062965519663857672) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806735) (lf 8707628904894762926116) (lf 61028331806735) (lf 61028331806735)) (lf 132507057856721)) (node (node (lf 3288473613) (lf 10603446300) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503480342) (lf 1062965521542905892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023641) (lf 855787287454646320) (lf 2023641) (lf 2023641)) (lf 1148553160883421374)) (node (node (lf 105014032031887) (lf 10604183582) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672815) (lf 1044957721847988286) (lf 69823216672815) (lf 69823216672815)) (lf 1990851) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3178869) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 9371810782835944980538) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595131529) (lf 1062926485121531916) (lf 128106595131529) (lf 128106595131529)) (lf 1080994218402152652)) (node (node (lf 42334217805837) (lf 1080943082922541072) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695688745) (lf 1004392886386851854) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434573) (lf 8781496945983028166692) (lf 62127843434573) (lf 62127843434573)) (lf 1675405039932047444)) (node (node (lf 3422724115) (lf 95665565057052) (lf 3422724115) (lf 3422724115)) (node (lf 12953395353) (lf 1044957720237375526) (lf 12953395353) (lf 12953395353)) (node (lf 8120901657) (lf 8707718990081450033212) (lf 8120901657) (lf 8120901657)) (lf 3514795)) (node (node (lf 4362280977) (lf 9371810772940340330536) (lf 4362280977) (lf 4362280977)) (node (lf 105015911309471) (lf 7674512142180183867400) (lf 105015911309471) (lf 105015911309471)) (lf 15638241445) (lf 3178813))) (node (node (node (lf 4764803079) (lf 79169333854224) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 131954818023496) (lf 59927477755949) (lf 59927477755949)) (node (lf 13758980235) (lf 846754799298150414) (lf 13758980235) (lf 13758980235)) (lf 140203907735727)) (node (node (lf 81604190059559036492267526) (lf 100065222246416) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91882494649641645491159056) (lf 1004392886789505044) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912724066449) (lf 1098969576328527910) (lf 114912724066449) (lf 114912724066449)) (lf 8121131113)) (node (node (lf 10671562903) (lf 17046683676) (lf 10671562903) (lf 10671562903)) (node (lf 7010609527555859234970) (lf 1062965521945559082) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2056403) (lf 3490073)) (node (node (lf 1026913085091496068) (lf 12482723884) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356260913) (lf 855758700152225800) (lf 35738356260913) (lf 35738356260913)) (lf 16577847527) (lf 3539273))) (node (node (node (lf 84122371432583) (lf 1597484) (lf 84122371432583) (lf 84122371432583)) (node (lf 61027123601455) (lf 116009483362340) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306155323589) (lf 765693303735009300) (lf 130306155323589) (lf 130306155323589)) (lf 62129856913489)) (node (node (lf 7600842263877932630150) (lf 9371657641756916432920) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443138213) (lf 1004396186398179364) (lf 16443138213) (lf 16443138213)) (node (lf 64327672045589) (lf 855777391849898026) (lf 64327672045589) (lf 64327672045589)) (lf 16443613373)) (node (node (lf 3959676955) (lf 7084369466302363254814) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244527) (lf 1062965522482430002) (lf 35738356244527) (lf 35738356244527)) (lf 2089183) (lf 3211559)) (node (node (lf 22542605918217) (lf 102266258800686) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 9002947931467330224136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132506789388457) (lf 3473749)))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 9371783759039157452854) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 8781397853597086302220) (lf 44535120437257) (lf 44535120437257)) (lf 62129722466349)) (node (node (lf 2885804043) (lf 14228676692) (lf 2885804043) (lf 2885804043)) (node (lf 131404458745999) (lf 950349690724188172) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 855774093315014692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507124990160)) (node (node (lf 5435957257) (lf 1080956277062172700) (lf 5435957257) (lf 5435957257)) (node (lf 16577388711) (lf 1098994318561935396) (lf 16577388711) (lf 16577388711)) (node (lf 1728663) (lf 1062952873400696880) (lf 1728663) (lf 1728663)) (lf 8523751489)) (node (node (lf 999903581552459918) (lf 7084333443002902364200) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 96114251527134608856825886) (lf 1062965523690389572) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 7315726437) (lf 3227955))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 139650460008506) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 8560136003903971360780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69826438324303)) (node (node (lf 112709673787531) (lf 7084261372214724771856) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416605737) (lf 1004396184921784334) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843418185) (lf 8707800041680603316260) (lf 62127843418185) (lf 62127843418185)) (lf 2007269)) (node (node (lf 10182728842672787832836) (lf 864793387331960860) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 1099000915765919782) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 8707746011679214305340) (lf 761931) (lf 761931)) (lf 3244301)) (node (node (lf 319523) (lf 9371873823335123632168) (lf 319523) (lf 319523)) (node (lf 140200551866527) (lf 6936714436824497684488) (lf 140200551866527) (lf 140200551866527)) (lf 16443547845) (lf 3350935))) (node (node (node (lf 11208302727) (lf 107212585238552) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 131955086458956) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 8560136005003482988558) (lf 59928820162629) (lf 59928820162629)) (lf 140203773452463)) (node (node (lf 87420906365063) (lf 864770301345923088) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920813158002606098) (lf 122605479002132) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 941365585509941392) (lf 7674692302657953431590) (lf 941365585509941392) (lf 941365585509941392)) (lf 2089211)) (node (node (lf 10671546503) (lf 7600815249972386922526) (lf 10671546503) (lf 10671546503)) (node (lf 9224218816401005428890) (lf 116011093688368) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2056347) (lf 3490077)) (node (node (lf 88859811120685952419553314) (lf 13690830892) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575921) (lf 7674647250169005228040) (lf 4362575921) (lf 4362575921)) (lf 9076870068535266164902) (lf 3457357))) (node (node (node (lf 92918464454789) (lf 11677491246) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049810471) (lf 1004392885984198664) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 6936777493816350752788) (lf 130306155323533) (lf 130306155323533)) (lf 7584194665)) (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (node (lf 1351829) (lf 122606552743972) (lf 1351829) (lf 1351829)) (node (lf 102762974726248130400632852) (lf 1062942977795948586) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 137454792966332)) (node (node (lf 12550627475) (lf 102265185058846) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 950367286131720252) (lf 35738356211743) (lf 35738356211743)) (lf 106994141370981130044981282) (lf 3326247)) (node (node (lf 57727112241161) (lf 8855301942174068244526) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 6051198665889813790732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1049465172316979368) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p22430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5840be81a29b93114c2b04dc7828e00926e2c6d11b6315dc6d84dc38a9a153c1ad4bc78af22f1a42bc3b910ad370625380f89b7f35944204dbd80fa01dc0124dbb8f5221243d94db989d20fd427d4db7807a031a3d3c84d0f4d36d632d8db28ff321343fc850e9b671b2c367859a90a7214c3f4c8350fd136c636f87129b5f1b042b586fc9b5b0e9c1b683e69b5715e41df8d508a0b052c28242eb8a2a0baa6d4c4ef0ac10bae1da835b06ba0bac1164da789a612ba6cfc36d1b3d369631486e30df1368e2bc83a51aa136862af86fc8f57210c3d5475590861d526cfc6e50df9367642687a70629366e37486e70b35366600e80ca9b2f13bc37386aa9b1f0a0c6904d8b8aee1bac1df87189b1303942554bf789d614125fac4cd08a6121a281c4eb0a052fce30686910f39025e2bb83c70cae1c5a04ac0950016025a5f8c65b0cbe166a5f7c2e306b52fae325864f0b352f7e0bd80db03351ebe3e087ae97bb184411a484b909a212a5ecc6e517a715b431986fe845b08b42cd47f38fe62f4642487d08feb210c3fa4bc7876e05846a84bb79092213a5d9c7f310921d4a5d6c5cf0e211d6e424875a939b055c6a84775814a0a445e9473980ea1dd442287388bbb17742ed852a90f3185433248578dd620f63688712906f168436b85ea844f071c2ee8226905b01140654757901e1d5a40dc0a50185204e02280a701851f2e6c687688f73175427947a18b6617f23cec5b10c6d1de63bc8709107e20b432146038c22180a3c3c0ab0ac103362dc86fc8193032400680cc891f176430a848f03e11e1641787b88f070fa423183fa8e6b20343e5472f8b6235e2396cd7b0ed11cae2d886370b1617f2241c47509061582208c41100491ca61f484f907f11c9e0c685008c07029411b45018136040c05c44f38b6217f2113c06903dd01360268500800b362c1058004844b1cd441e41df907e206a003c18102fe0092002c2f117be001c3c3872d0f3e001430181df0e5e1ca20efcbc71b1607cc0028bd10382180c10c8bf10b92001c3c2872b0eee077c1858beb01f62ecc3c187270f2213cc5ec829f17ea19e416883df1b1d001e5e38d8b04322fc42e480050c062f4427981f30f3a070411382250afa000400381e11ad60b823cec33f1b1d1cbe19d872e8f370eb433245938b261992392c72500111ca60028bd117b20be41788be3139a2f7a311c28f00c608d42c581f0859f040c16740058c46185400246239b16082c5e381bf04322fc42798bd917ea19e418082f117ee2f7c2d086a5000a18445f9869d10f2188a002c2f917c600141788bdf067a2fac17f8bb7026e362c19d821917e2082c5e385c9037e13cc0f98bd9038a08cc11b8837052602640528777176604bc5d6872b00b2040c42b80310e520022002cd89000a1cbe6c5820b178e06fc18082ff17ee2edc352813705c100166c581f304162f1c10c8bf10b921e743958777106e2f640e28bdd000a1e6a0ccc19901e500166c5820b178e1e743958777037e07cc10c8bf10b92078402c8bb30152001441b87a10e5e204c0e285a10d4a15fc3028234906f06fc13281df03c20c2c02c8beb05262eca279c4f30f370c045fb44f385f22f8c5ec825717e608f45e88611038a09545d680a5046e0cec6cb8bef1b1616ac105821905e20bfc5e3844317be2edc0df84f30d4a04dc170879b0e4e20dc35a4d97808e12040654d958c2e15826bacd7505ad101e1f68481080d364e1f485ab09f20fea6c8c5390a09363e17c8be29b170be45f1830117ee20ec0138047175a013c5f7804b1b162eda6c6c8450f35362e27c85ab031a362c41181371b11362e3528d8985e22f7a41dc2f906021edc37d48238d6a050c408c73310751ede0e285bd03ad188e30385c70c4615fc411884510211c0e3db879a8df71bec2a687029b0f045c05c4d8587da101a6c1c3e907f61ad46c0c7c9107320bc41c47b7908a1eda6bfc06303d91cf616a873d108e1e4a6bec1e903d600542c5823890531cd44144d7b908a1dd26bcc5cf0bf935de39687788ecb20bc3b24d758eea21143c84d73908e1e126b8c00b001a07b42c5823485bb04dc16e4d6f87da013c2e1840289e713cc27c8bef0e9f0fb402785c308091cce399874e9adb21143c14d6b8eee0146423879c8007070c001805105be0c240f7448f802a08d2244c48f0a9612223a1c80d0e851f1e41f87c69ad3071402785c303ad359e02380c28edb20fc3b64cc78b5200dc0e94bed8c3202b411b4bdd84e209cc5d98bf517af02a45e9c615046903ee0e0805904fa078207cc0f9002a03ea5e7c0550b920782134cbcf04d22f5c1408bdc84d309b41348bec979f2f2c5e98277179d2f062cd86510c6d273611e833f13991f5641a87d48c072f1c5ec826717a1180630185810c011bbe0fe81f517811bb6376827d04e233e2376cccf04d6331a28ac6ef0dda166a224c17b0049110e2248515088514061f685010b7e101a6b2c8490fe51fae3fa88430eb9119e22684668e6f1cdc3f54d638aea103c22984c90955358620784ae9abf1bac38a4d5d8aee1b443758719052e0d726adc61504710d6636883ce86af0d642af83569ab30a740f84d578b6617ea6aac62d0c6a166a6a9cd5312820d8c4944d5386ca0da44eb4d5182fa067233bc6770ce23522053c0a3014e15820e7c1bd039d) (q (ReplayFast.packedGroup 6 0x87434d4e138142030a708c40f0951383e6aa86e30df137c63178df09c1b11344004e0b8a2e14a40b9483f8c661364351440180921002076c40b107d03a607480ed00490b8603182e08b87170c6c24e098c1a18da703c3c50339381602484029c0702840634e018a5206726ffc6d1078a1c626fec3bf0ec71bac38946cd8fd21d8a172c6cd05ca1aaa215c50f0faa10aa6fdc17d0345023e01e80c7002a023a6f4c40f0955379e20584a09baf02242fc81350266110c0248da78142032a429c0490195127e429849e88cb0fd427e84651b071f7c3fb47f38aca0fd43f984fc9afb05740124d718aba12c26acc7fd10a21c2a663c44d09412f3e0ae813897831db40e748558dbe1c52426c7cb05bd2126206857e908f0294065442d8bca10b2422c615046d210e36f8710907f113424f483588e21582418c60d178120be6f38de8905716ac6c14003838e000a412c6c91bad20862ba8da6902b07246be46238392188a3c1c5a70f05123e0e4848e8ddf07ec37742dd83860b72407c1ff179d1f060e48d70837b06f466342e1838e356216fc1c305bd08a60e182e083c306fc0f041c1838208a21fbc3e907ed0fe61f483f887f70fa41fd41d3837a074a250c56f094113fe27484fe89f713a427d41958ae60652385c5710e15127e2b7849e894715bc25141d1837a07420e6c1bd03991e063e087809007203c40147fb901e1fea3afc80f0ebd1d2e41f874a8f8b211c3e2476b908e1daa406c84710491f7e41a87de8ffb210c3fe47ff90921ffa3edc8490fb51e2e424878a9003213440047b1909a1ec23dfc7bf1061202e3df8820881b203420647ef901a1fba3b3c80d0ecd1d2640687488e77203439d4809905e21523dec82f0f791d36417874c8e4b21143924807908a20aa3a3c8450e8d15fe40a857e8a8b202c2a24805900e1512401c8090a89200640185448fff20142a2450f8ffe143a3fec7fd0a1d1fee400850e8f9b1fec287440d8f9a10326fcc15703392eb62bb8bac99db14f46764731899e1cc26e9c6df1ba5364e01c8d929aff071c6bf477583921dd26afc5771abd356e0e48d5a87ff0fb41ff440587da1012355c4ef0d5504e6278813883af07140eb41ef838e07ba0f8c1c703e108c60e4823083db071c0f641eb838e07aa0f4c1c703d11426275850888b70fc422d440187da1002201c3ed080512ae2ba84aa8473072411c4233839208ca11bc1c9046d08d60e48234895b15d425644a98aea12a2257c575095d12c62ba84b08e3315dc38c47118aee1c4238ac5770e290bb60e582ec834315e40d0419b8af2066a0cec57903391c4e2bb87128e2f15dc38b4dc5875a37126cbc6cb1b2d180e0e4860297db07245f641a38af2068a6fbc0e302fa0eec0cfc579033d37d601e808c9be7054418b4bad8d9e2eb26f8c6291b6537b62e885fe9b9715d4207852a9b8f2eac60d81ff187d2f7e2bc8bde8fc3203c3f04bd18816119c2148bd10fb51fce3f984269b7f36fc36d4d6181b6037c0124cd183b6332a032c9d900ca27a439089e68dc71b8c370859a8fa7210c3e9452d8c5e371a032c9d900ca372c4cd89d900ca33446e786df0a2e144c38886550c7214b429d89db13d221d443b89e513c617a42b7840b1bda277c25a844d07ea127c6b084269bdb1b7c2b68df09b9714f46e7406593b201946e74dc78c52166a032c9d900ca33440da8ceb119a33be26d8ddc99db055c04381728e63196439845078352259a032c06513b50ee636f8097878e374a032cdcb0dbe15dc4cd83b913b206a40da8967119a354c4f4887510ee055c41e8de70bd2278c67589df1bda12d44e782b300ca147429286cf0a0e025a675c6df18eb15b43198bd316cb0bf437c450793a6055c43b8875133613646f689cf03d6076c283819b02f205ec6e345078252332c20bc2fb02e5025e4e9887710ea266c6f589cf03d6076c6768cdf0bfe16d42d982fb0a0e33ac6778c7509f22792032c9e30dbe20f44e9887710ea15dc4cd8711012e193c4e781eb03b6019420b8b65096a277c6f8c6330df237be35d86bf17d5105e34a8cd280cb15242a7852b0336019420b4cd193d21c744f5479f907e1e7a5dbc6330df52d965b28cd1044e14aa3d9cbb70f6537b60ab857901c6066c0bc817b1b7a05cc416812c9bd7055c2bc80e30266066c03b807d02f211226f4c5770caa1c4438a85250da20f240738da69b1315e420784d11b11371e6de817300d6371a282c53b0a0920f62bc83c51079379e2bc865501ca1c442928da69ac31f8c3e747318af21cc2060c0c100491cc60788d6089fb13a427e43b9877206a44ec4009801220343984ddf8dca377a282c6c10a0937962d8859a88af060422b85609bc7021c6f0c4db0265377e1de8dd290af15dc42b4ddd8a7a021c09a81330142032c02480450882149c0b947e3909a1f8a6edc36f17dd376601e80c297bb07245ee4dd7872e35726e9c5771ba50ee61b783b89bab17a429a806f081612f42154dd38cae1c526e8c56d0c661be26c8c56d0df10ee66e589670dca0efc0be835b03960ee44e683389b1713ac2b586c11b210ee636883b91b1527361df85771399372e6e589e89aa315e46a84dcf836623ea282c4eb0ad614126e6c56d0dfd372e4f5871d13b135760ed831697af13ac28243b98dd60ee40be8dcb06ba35745eb4dcb8af2) (ReplayFast.packedGroup 6 0x14024fdc2fd16422dbc0fa8b3e92d31a9409b82de909b175402f81ee871f1a9409b884d03a50e0e0f9838303d607a42ea805f071e2c541cdc20714fd0e3e0f9820304023bb21c1c1f3064e0c6c5f783831616080c1008b971dd22a3a1c1c5770af20e0c1cd838f12d127d62ec81ea93df0c0457f47bb8e861eea4bec97d050e09fc55f497d95760a0c592496b80c607a21cdc39b07070e0c4b5439b8aee15e44b4897d073628da4b9c973164e2a1c0fb8afe92e725cc0fa81fb14fd25ce541820115e525a62bb8579140627d45f7896892db181c312496992e625b41c0896892e70e1c1cc89ee92d715dc2bc897313f60e1c4b549738aee15e41bc837b12e52fbe2a9855117dd2cb65838b6103ea2cb2777c05f03d93bb60f581e90baa017c54a4eeb80be07a2774c05f166f17540f649ab93563ba45798203166d3ba60fe81f5162926ae57f8b6903f22c9a4b1c5cf03d9256e4ad8963072a26aa4adc39b072e256a770c5791dc13b9e4d98ee51286069419a89029dcb15e44c14ee19dbe3b84771c1b511813b8676f8579122d3b7e0d781a911693b6e2bc8edb12c11db62bc876d12eb0e1c1c0837b12e91db62bb85790eda287c1bc897a8edb15dc2bc837506fe260205cc76d01713b760f6801b0b353b6e0d4891c9db30e641c6897c93eb15dc2bc89f512da0e4c5014ec980aa3b2276bc38b146d0e3e1c7839113090e0e2bb8579070a0e0c1bb89809d8315d42bc80a11d813b5630581c09d8304947604ed38cf23b462e385ec9d9f01641438ec89d9b017c0124ecb8b9e15d42bb860d0d22198a26fc43b09bd3b262e681e09d770cc41998eba917f22fc0d288b29d8f0ca41958eba9d8b02a46ad4ec383c217b4405c80b0efd3b0602d80f49d7b0f8c5b04ebb9d763af448e4ebf92c223e40d588c89d7b069447c4ebb8af2258275cc5d91afd3ade054828f046935ce034806309550b4e04e82d2839f00cc0e742d38c1609b41698d7303813ad614b82349c9f0ebc7274eb38a521c4438985d905360c840f84e03807a049470146518ca2104c25443fd87fa1212758c4370b6a010c2024e198a5e3862757c0631cf105260b083ab034101f629d807d029205ca756cc2f193a097c68f4403808616d421b84029d571844754c5bd0c6d3a9e02380ca9cbf265c72f89549d4b076c6694e8d8ad615b46c24bc38b7616fc37d4bb99786080c0fe820717712f0e746820503f22f0a746ce8d17793a8e12d81f918313a86655825b1871325664a8d0b196608ec68e4c959d4208f41278c949d4332941218cfc9c5b18547164c11982232cc61f82511a3930467508c35049e3042750c25b04aa329274fc56d0c6a1bfa01fc03f0125270e36b89c29d3b1b5c27c89c29d37179c6694e9983f207f464e4e898d2213ca69bc1830ac1006600c801b1b65349e2de8e8903ad32ee6938d371976095c6564d37849e094c69b4d27993e349c12e8d169d2f01043db4e95852207aa749ce330bf93a461b883e69d1f18541194e8d83fe321a745c8d3126606c447e4e898022004c6d94e878ad202dc0c742e18bb20b82742c43f043a110235ec56b0c5e1af437c4e83988a1b5c61f4e398bf238e2077c3b31ac103ae07780eb00493a060248e029cff02940624e7d838e071410f4e7b8b1e16543334e7983e21b3c2ec87189cef135431986a29ceb1b7c739cdb10e2a192c6d94e718a4e057c25584590049127e320840b089a127c3854d619cca3582737cbcb02ce31da736c5b1043d35866b084499cca06840cf815f089139ae6d987169b6b01fc03c80248aff028407b45439b36113e3898db50e2910362a1844d089e1fe42bf8057081939a637583a70e25399e04481329c9b0db472647d188161fcc21387d10fb6061c23340e1882a03842554e438112390a732c17902ba0672641c669072e19046414e6389b604d2730c3a707cd2f3e0bc8bce9cbf06944874e5d8bda01d472dc73b103d375e26d8dd697830b642d48bc10f29396625384e09caf02946db44a3889a128a72ac2af185d394e488871b12193946473871b11d523960d888e49afb057c6be4e4f81c6067a726c3a507cd0f9636f83e49c970ebc07181a09c930ecc3894e478cae1a6a215c56f081610aa6dfc5311b7e13fa1f2c6fd07ca36c2722c0d518ad38662b283f51c311db63b6873e9c8717e426d84429c83340c36b8cfc93f327e47218e4119ea096c6104e43847609441278c249c83090c1228c2e93f327e464e8c0b049232324fcc9f9181209546474a318476094c1278d0c943b090c1238d1e93f308fc11e8c0c93e7348c61c82491a0525c64b88a1d14620e444f949719c8227e41c589709c830e541c48397130135662058d5888731c6c51d442f887210bc29545d18ba617442954e3f9c661b8a71ec56508d6360c27f4a2f945a28bc38d8a2a9c6716cc7194e3b8c66031a699c3f509f931fe63f84f91a6535ce6b987929c73103c26784469c6f1afc37d48318dfa1bec2ad86e10c6620c271ac56d0c661212418c8310951119629784648c4702a43114e338b621bea718c0f1096138be30a8291046938b605282349c57196426584ac9c530fc42b046a98d520d6a713c655095134ee1fa8d3a9c4b1c6c4f54e23815208d2710c5b91c3f18342cd4e1d8b76100a70dc6c70db5386627d8d8308dd385e40087d89c2b))) (q (ReplayFast.packedGroup 6 0x93c57b4303847a2a820f3cb6115fe090c5a3408f814a2f741d1860280f701ec75d807680f701dc0f38333064e26ac4b981f30aea0e6c77986b11d823b2c04789ef07a201ec0528ab7153a2a0c4be8497141501ee01e85530aa2148c2a384df00f6032c21f84f30b1e164401286fd06060bd409c44df8c02032c21fc55117a50f4601e80770666023400a80c2811f10ec095847f011d0e6e03b83330735079e03b833303ce0e6e2bc83839252259c114c1a511f5079e03b83270d623bcc0f9822907060e6c2ea81ef03ce0f360058015018d0e0e0f98077007a017c199808c84531ac477981f300ee14842898229007a04ac02f884d03de16042c585d90666024c21f84810d4218da114c1f3073617540f7806302661a5c27941e78baa16c42798481143101de31d84df112e08a455785230a262bcc4d8817315ae01dc5968189128501de11489d9155e23dc7798af30a26148c4d88173025627bc03b8ec1007a225c1e683d10c76137c56f8b510aea0e0c0f785d903ce029455b8865153926c60b7863b045227645578897079a25cc1798aa891ef08a44ec84df0c761db616088da8c7708a477344df845227645578ef316a215d42bb8b6115fe090c12e8b4716d602945ee82650eda0a341498295164e2b045b685cd00b2137c5438973005a26dc4d881e10c76125c3bb89b513de1dac34b81d10b4a2da226fc22913b22abc7798aff16c2090c5a380a504ba2dac5ee876d052a2db41498ac116a215d42bc84df12ba26c40698497118a04ac4f744df845227645578ef315fe2d841218b47014a09745b58bdd0eda0a545b6829315820a342ba89ab11ee27bc23f812b09bd23de114857510cb125c524476d845227645578ef315fe2d841218b47014a225c1e68adf0aa615441ad8acf05ce21943b68af30a46144c6de82f302e51db611489d9155e225c1e685510aa60d6c7798aff16c2090c5a380a50ed9101e02485bb080d1db611489d9155e1db477985230a260bcc6ec8172912f08a44ec8aaf1de623dc5b08aff048609745a3889716d523de11489d9155e3bcc47b8b07047a095c57b8897163123de11489d9155e3bcc127823b11ee2d3444bc0a517ba180c1da8bee910f1304520476d8af2260c46d81ab12050f362bb8579079a1db456748658aee15e444b88650732221a567cb0b16fa093c5b149ef93de2c42563c6530c9a166a557cb510452276456381d70b7a2aba563c2ff04520104291851302e62bca55fc437090d2a7654e8abe956f2e445ac8243163926160c98984953b2b1c121824b04922adc56788f315392dbe005800d01f92d9e5098a110e36283a5a8c33516a12d766d7814e96a308a45794ae7814a2f7256fc5530aa2072c0e4835e9563186c2cd480f835221a20dfc1bf101d2abe2a885470e020c0435843d18aa6148c173813885c70b8c1e84a8f80be02321cdc39b151d2ab62c582349553154c2a885770af20d6c1af831b1dc927be5b3824f17011ac647b89ef0d612a9609580c293df095c1278b18845308a41b789ee954308ec58349fb8022032a114c22913df0f8475e48f7971a2d841298b0691e7011c3db46b18aa2151c5b5870104ba27ba283c0a504610f7e2db804703ad08a61ea82290eda0cac2bb83df0a0e0e1c48845078aee15e4479837b11ed0f7e2bb8579035a25fc1bd899884530f542bb857904520f7c1e6832b155d0f7e11482fd05de0bec17c8b0b15ce2dcc5cd8037026e16b40e9876f0e9a15e4283813f035a259a114c2f904520f7c5858b6304a608ec5cc860316a10f7e1ea85770af20f34195832906360c2417782fb05f23b6c15f89fb15fe2b7c5ae85ad026e15dc35282df0f4a089435a86b10e3a255c09e891087b306cc47a4229954a15e45508aa91dda0bc417f830107b22d8456f8b5d16de062c1b18031026e1a9411487a30e662c8409f43d9954a2a845548eed1dc20f542bb857907be0f6415f823f16fa3b1c76d8b4d07a2085c149812c95532aa41ef8aac955f259c0d688fa954b15e4283892895430f5417c8ee115422a9457f825f048a2dac5a38611155e0f745b14aaf85f215dc2bc8ab1069a033c1e783cd046e04c4096828d06520cac7638015001a26ac21d8092954b0be41ea85770af20f6412882bf047e2c2c7638efb15ed2a8617c83d50aee15e45548aa107b20afc11d8aaf1d8e2a9477dc34d07993be618d8ef78baa07aa77ac6a504512ac65588eed1dee2adc57f8259047e2c6477a8af69def097c128824516d62b0477a8b4695632a745548aa1049e094c11d8aad15622a9477ac61105260d341194ef39dda2aa4556824f15413bb67768aff04aa2c1a778c20304a2266a776c25104b62d82774c03300ca02e276cc5b71db13b9614683d09db3086c76bc04103ad213610a884c972f162c31b4b3f835a244a58ac3010df90b4e11f82d2952b0a341f3439b87362a541008b148737080c1cd4aed80be2b6e2ec81ee8e4f00c43934ad783e62b5c0fa820315b621345764b2588760242590c1ad122d02e605c81d295e73b944a18abb834a240a0f3c58f03ce0092547caff150e08145b44a839d9625dc1528a258baa07ba50cc5210a26175434b84410bfd25de02f805b05491db62bb85790eda25dc76c8ed7130925de3b685770af225dc5128393143129fe1778324946f00c43a18a03830e) (q (ReplayFast.packedGroup 6 0x16b401b81d0838300340eb400183c200040e04e819d02380c2204f278abe068a792c5b50bfd3c8e1d98e909e43016c2bf4f1f825205e40cd4f1d82b2037c0cd4811915a06d44814141826e13e4352814110221ad2538c4f910571a94415413f826e04fa0d7c1af1205031e0108013018d004600f8011018d16fe2df8e048e3f293c538871f14e93c6e5268f198e3a1c845394f178ba23a4a78ac997132a1c6c4cc4bdb97b60acc15f89ce8ec70efc0be87631abe14a418181a29e2702a4118419582ee054c1c581949e071b7c41e4eaf8b5e1dac0e84ead9d5a3c0a5b4c23316d208da73cce791d5e057c0d14bd78a762f5a5dbc6c106e22eda788c617046d105625484ad082a03ca0e7c203039d3c3e02c827103c13ab67878ead049e09446204ead9e1e30dc12d8eac9e1f097412f8253185d3c0e7878f03181609847564f0384ae3c0a787cca71826095465a4f0d8d920c5a785c617046535762b586df0df1142e3638d5c8933142c24c87fe9e13149c0cd4efb8cb23bea783c15703413a8e37587109c470c6c14c820b03d1130e52084c314992c4630c82348c7b1844711437f86fe18f256bc1b315ad2b7e2978ade8a830494588440d8a821032738c24f1d45127e25a849e82bb05747384bd1896a2f42068c58f01a13c1622a861a9e0709646064f018cc23bea772c4cd025d0ed600d802107de03cc25542eb876a3b94175435789a20d5a77ec5f51df910b61fa842c9dff011c73f4efd8be2166a714c4ed1c513bee07384cd0593114c25642c5858a0b244cd4dc98aea3722715c4531c553b9e23f847509513b960f282a89dc31f1440c44c988a613247084da9877a113a38bc59b0a2a36a21d6c6d1075a1c5a76ec36714693b6e31c82a49d97365c5f54ec786ce2762760c33513653af60aa814502e53aee36f8bd29bdf1b7c71c8def0e2128ce09e84fe870f02bc1c34a2194660e2c510482f8dbe20ba75ac0a7019535be5fb85090a7235ba759c5bb1b093a9e01685a903a13a563df877e8273051409c4387825a04d406784b309410dfe1c3837e9d13195c73dc63309b21a7a579c1fb1d910d5e2078af28397072c0e483569cc70c6c3894e398dbe374271ac0e70cb22082713c0e1000d10a620584b50851386e03181ee9abb054c1ca8d5c82ff016c012413982fe04e2244c4d90911381e2d281d29bdb018c0794de9865207b2076c4b501d9374e05081349873195c61c4da389b61a8a6a8c919059222c269dc1ad11e113ee1fa85310aca13ea69bc08b1c712c7620784d1163934ce35f86bb0b3534be6bb873e88b7186422d4ca58972119a645c5810ccd10461f7841098731b441e1871897df1b4438845fb8b6217ea39cc1bf00aa1ce2165cbef141e0b2c4d14bef85660aec4e24bdb93460ab44cd42e386be0b8c1ae4bc98d7e1aec5f8400980121df2217c42f0bfd1b361e18dd2894712dc06a81950d9a128a4dbc5dd03dd17f62e885fa8b23163c1f7859507e226da2c4c5890b2217f25dcc0a100b603ca2e1c0871cc5013e02785c2900b1ff44024b9b97860ffa5cccbad1d252e4621d86008a7f07a40f580670bb911be308823688d311a429f846e8e071c0c1b54b8d8b7e01246c24b818da21c5a5bec611046520c6267840f10612dce36f86fe96db196407384ac96d7187470c4b6981520aa25b1c3a71abd287e02f8090930312b4258840f09c925ee1d88e9092eb088c1a5437f86fe0de450f463d92ea25ec4c044a38c7a128a5accca7143a33fa173cedf122d04e617381389633195c58c8b0a96a330e427c8c04969b160c2c585fe8273055409c4b479a32328412e8d2e964f346469184f918f525ee1bc897a963b111c22085b51b092c66350869f0b6237b2588c05b007a0242585c6df0cae1c4257fc4e90aca1ffa1ddc3bb1aa12bde36f83c70e2515ce2688de8832315cc226840b084e1f3c3f187f9032212821e0c16107820682579c0e70cc212ba56fc5651a6525ee1ba837b12f52b5e0db88b4835f23d40d788ac959f071c76e47f38a5e1fca560c5371c352aee0d48aba943b08ec50e4ab78b9e3a22557c5d91d292aa60338eb2954302947534a9d82c2381a3c1c0350f05123e148848e950f055c6d14a838dca0dbc6d742e985d2365a50cc17d033527be04484dc936f1994258480f8abe1bfa377c4db101d137e19984de8aa32ee42a886ef191608045e449b590c6069c42c49b18d2e04ac5dc8c9490cb136443249ab86a615824bec3a907cd25ce04783e691ef1b9437f45478da2151a44bc4cb10cb0fb41f88e34901f0fb41f780870a7a1102376c4d30aa518ee25a8d3a8aa70fc41f78e268aa32ee45ed8ca503ee334a2a3c15b0a55148e2cd80d11149148642e81b310c5144e407886289bf21740d28862887f0e8c1f340d180421c8438d88a911263a441d983b1074e21a411c888101a210fc26f40d18e3622a439088931d220ec4440801b1b8a07c41d988690cd60fc41f78e7b09be033c06884ab10b21334268889b11323a441d383b111020ecc36f857707da0fc4276802300421bb41fa889f0ad634da26fc71b11521c844498e91076621a46e2888902a60e9c446817706e606543b087ab0d8e0ec44408331062e076c438443f87e20fbc06780d5096222721e8c6390bc21a6a1cdc3bd0ec50c0e05486151d69079e0f38303169a) (ReplayFast.packedGroup 6 0x102671f86fe870f370c37f42a98ad6369428183ed0b3505ae2b7844d1002275a0a6cbd501b704345d840578666015c1d78e8a80e315bc1c34057875e0ecc50983af00ae1c6c5084057874a0ebc4fb86dd08b20eac4f8815106e6283c5088537126605d41b883311346015c506856b176e1b046d78da5140e1bec37082330ad208a43d78367016e04ec17f82f3029a063c4fc80db01961d7400a875503d20aa40b540578662268c0ba85370dba1b240a8887b10fe15c4274813d0ace015c786807102d61d443a9884b0ff220043858409089618e424c89cf141501c62b3813d06e20cc44d1806d00e207fc0fb81fb140a36fc26d86ad026a1bec479822906ce327202bc567027a13a429b85710f521eb43d58d650ffe1d5c3fd88511e9a28cc0b5870b0b561abc0388057093218242e58848870f12d420584e90aca0fd43e687f90a1e1f6c3e787e9070d124e0c4816a88b30ccc1d788fc81b707cc06d433f977e07ec64440db8452327416186c90ae20e941d783331422283c19f88fd02a214dc06d433f98ea18cc7858a1c81b7281c2b480b7181a0cfc50284db1962036c06580451b1631b409e8a0c81b72c0c06d8459189a282c249849510090cfe20c8071177e00f4065801501250aa60fb8201067d019e2bc80e31bee393c72582a90ab205ec28c852900ce162c2ec8237054d0aa60718df71c9e0a84154817b1089279e0788e2a85cb1aec17249e58c0234c24edc3c701c63c1a4ebc7d908d50eee0ab83ba885301146cc814e870f10a4036838689f71fe43f884fa93a718346458e0889cb10ec27247b38f661c2a4e7c4d3095108b611682a691f71b046ae48cd9996315c13e8cf490ef0fd45e8433f9982332c19f8cc88dab0a6c4fa4545863627d2114c9291eaa08a42a283af10ee259a2a2ce911ea908a67a8899b13d21b544b385450bce279c2f489db0bc239dc11488cd034e24a2114c4db1252377411446d59ea2266c7ab89d3139e076c2a289e90bce279c2f489db0daa1b5c7aa85e111f6233426d8da30d4218e44fa8f2313d60e5c4f283a513ae1b7438588510f5620940a88f5c93cb0f9c37b8ce891f724a47aa8333036223ea4f1c36d087d277e0f589f50d9e210a2a2c545125121de199822890eb06840cf85290abe3922418c1eb12d607a42c7800b089115167af8f5713a63d440328f5706e215144cd815113d221d443b89e50a6e1b1c2b58a830d8236bc4eb86fb0abe1b8436f8e2513d60fe45db87af027606c40d288cd12ce393c4e788250f5a1eac3ab885102d63d1403889e31062276a3d7c6c10ad6362c2848d6f1c3a38dc183454593d23d7c7ab8f5100ca04f47a989d306e23d647ad856709d2266c3638dbf0d5a1bec31981a512ce05444f589db13be15c47b083e7075e0e944e789d7104a05d436e87ab0f5e1514428844b089a1c2c4f18639099e38427b0c37307cd3d6e7ad8f5f9ea201947aec33311f53d6e2978f571ea2266c0b1813d00e20ce47ac83711eb605ac0a889d29eb704f429785670ea6359427f8adf0d5a1bec31989de9eb338947a9cf231ea53d5e1938f559ea201944944bb3976605aa5b2cb650dfd3d461988f509c4b27a471289e69ea706944b34f5193b20cd447d81b3125103ee13e805901f6035c3a4877c882b105407c4f498b6a3812405c5c90bda202c07d472980721ca202ec05d02da0232761c1f90b9201647614ef5826e3bd2757ceaf103120ae2e485ea904713e401c81370d4a208a2b9c4f9007220aa22cc4590ae537fe7a48ade953b2a742af8dfe8783038c1e04387881611341c384669e9f028471d42e58dc20b927a6c13d09f93d2e1c889749e931fc43f180ec9467159c5194ca58ad202cc6524f1f82ae2f7c78f8dbc9c2f385c2334f478c3634ca7a2c3910c821b743854d2588a6358c2078487024a110268ac71b1389294e0be86eb077e0d72000c5cd0c1609fc00045eb83c2202c2f54527878e03c438c855b0abe12c429381a2942b018c14781e88f0f2fb43088787046d28060ab819a91bf237c52982bd140123b650a82b911d9151e2bb8546868733e468a8d250686333a05cc25f0b5202e2770c24d191927b60e381c905490d0e1a1827b061627b20adc15b02ae0f22340c8571e163a3c38846778d0219dc6a1866d1a891a066a38d4b0d02353250ecee11462287467a4ee1993a32d41208c8e9c6f003c1764b998dbe2e622f7c96f034a23f21fcc62f1c6d00ae01585a1084613e41fc8ee10bdd3d0e13986449e83055c50c4f3f875e0f9a4bac17506ce25d279ec29f0d413cee6d988428c6318c42cd4f39846a0e8c11b4ec786ca3b1a79bc67f106d3cd614785d51afd2ac627684ef0aaa155c55846b78b561ada78dc5b50809360622f841f07ed0ffe21983fe8d6f13e43948d810d6d1c7e33884c5892e131218ec519063a019a113c71f1e323c6c38d8a5080cf089c0f780670a553b8e21b8f2491a3043c24b88d0910f221c46d40a38186028c0cd42e785ce3b7c4a181a711b50b9e1738ee313050b9e17389149e67005400680909803300479981870312306c0fa8c2e980330045ff818b18d93006600818b18f607d46394c01980a07d46004f33830e06246064f31802a0034046496d8ce625b2797cd19195e07d466e4f2d8ce225b204ac171087a02520a1c0b702853cae35282de9e53)))) (q (q (ReplayFast.packedGroup 6 0xbe417e8b0116f216b40e948d186360a644b547bb8f760daa455c5d9053607c23c4c4ef09da38823a6c20d1ddd04fe305813f0cf2171c3c487bf0c851d2e2ab851d0e211c0e0fe8b128a4f08fc114444785f22a2a0e8c0af0a920fcc2aa848d09d62a5c41c8a7a827f09b476a40bd83a22bd417c81d115ea0bfc0e88af5017a15242ab83010e0102f609f8add017a2d2c0e88af50ab2155c27588f3080e2d4c1788301042e08645a4835f16b62a145aa8447104613e42118ec714710b7638182dc827f02f40e88af50aae1524180833111e61c0205ecb4b03a22bd455180bd05fe0bc41808add16922d6c0c688231ad22d4a05ec33116862d2c551825503a22bd405e800b008207544cd89d9150a081c0fd83d716aa2c8c5a7831b144902f627584f10a4e053c5a58aa315ba06340e88af505e20c045a48b5b10462d4c05e82171ad102f627581d115ea2d2c56e8aa3031a0bc45a4830116b6208c5a9804f08ba00c45a18255150a044c05e873f0e96059c09f452796862d2c551825503a22bd428f851102c622ac56e8031031a0bc45a4813f0e9a1d042808abd02e600c45a181d115ea071427684f100b6009404c85269157074417f8af4888f13ac28d8511088a111c23c804e91431724787489f80863aca44ec5a503f217242f6489b84e62bca44cc5cf113520e627c846313b91dbe18d8eea8eaf0cec77a41d1968622740e88b5b0dee1d5c5ab41d1968608a4128825315462d5c0e881f3040607d41008b5516462a140e385d5109a3bbc0bf889b0d6b0c6c15341d1913216b444e81d10ede20e4275840716a60bbc17d8b4915ba1a9427c86b4913b2d2c1278228913713bc27685b11c3d2266275803b00662d4c2038aa2912f014c084807482ff00f427684f1014205fa445c5cd1d9e3a543224261847a3102126c88b049a30841258c2e849b09841268cf4911730dc67f82491a3d2226444825104b208fc64b48899112304c11d8c2a911309041298c08910b094412c8b1690ff16042c1866481e7006c01080f290f714bc6dc43cf87922fbc1e7435986b20f2243ac35513552046408890311b606c44a1481195ae2044478487396a230ca35bc0390d6d0c76294831c90e31bac6d440b9806602e2435c27911a121960188a02885b12fc216485f8ff237ba411c5ab104521461d98874909314cc7a646818da21a02422c5a71b01073e12881ce8a8b0a6c2a24825824a2ee204ac21d01291ca62d58728901f084c77c43b587e20ed22c8c5910045116e056845a900302b458845538aa6008a376c6ed00451fe644b80228fd30ae415789d8881b0a3c6bf858b1d6d0fae1f5840c85d727b41754191896a0642216c531085911962b28464876b0ed401147cd807a384a3d7c03d014a2a923d5c29d1d711ea6473890d0362254a3aec25104511d5e12982288eab07240068021015211220cfcf13046205ec0cf475386ca272a377c53d010605ca366c6cd19e209e462846cd84e609c463246af8d5e09cc1388bfc8d5f307c13c8bf88b97321c6548287189514e614b8ec48a4f061c6c343d987b22aec69d894287b3245c1ec898289f719840ab83c701e2149c0d185251ae1137e29884e90ade102c27d40238a72137c011457b980e30141278bfe89bf137c4494539804606a443140d189b617fa011c0d1111a15ec42e88630b9615ec42e886310d214e444f813d0026008c0a7889d0b2a163c1d28f2311522f1c44481b110b237dc64188808b9706cc449457b8b9621a42bd8a870c932294449871d1151172e43489cd0af7034444645478d8e05443fc45398ad615ea281c3bf02fa38041cd43ed9bfa14a46d540d3810e1112068c0d309be034c068886b06660344069885f07da0c9c44543ed81a222740698f2311560dc436481511e7e22147a288510f562094198887281a30fb42ca80d111410fb6069889d0ade151c431885d02ea06940d8886910b2219444d844d1e4622a436e86c50a060fb444f8aff109e3d1444083711e7d140e1c6839111120f0444043ed87da140c28c88991c96127c44045038a720fb62b583ed0d82140a2a3c33301a514860ed82ab1981144e6878d01049e3262250cd0919f6093c64943659a2a2722069c0d311260a0c29088630dde172a154c53d0a8d034e2cb85990b0e16542c780d30a462282141c8a10b2a165c2cc858f0b0e148a11cc0e31401034e449833b113a16542cb85990042163c2c3801b01a6144c452871d113222a41dc8f0310c608e444081f106ca05d40d981b510ba2164042815710ca226c14187e50eb61f6c6b284a1030e2b7c44f853b0d820aa2250c569096a063c233813b07ea05cc29d889e850712d4226840b01da0a0c25045138a26224a069c89d002600842c78587003617fc32486af01fe024407a88a5113221c443485e900de034c5da46af914a19242c3858f0bfe224c19d85950042006c38e8859113221c445485e90d5e195c72386cd1616349c58c81ef046e154409482a48d5f224c4348871113a008400d888101fa0acc06a8c588c93161c2c785ff1126006c452871d113221c445483b91e0617a444081ed11120acc7524283850e09e41418cc08c8f0f1441e81611e4d18264da88688b9706d442c457b8dca15e40be8e288a6f184475b450f8a9e203a1c3c6e5070d12665098377147d1166323857b0c91) (q (ReplayFast.packedGroup 6 0x184406c8885092e02ec587845d07fd010e16e81d104de07cc0e68527017a12340328251110a0b04161840d16362c4c55a82ef05fa2c0458f89cb026e1a941178f2b0f461e9439a87ef044a09dc58685bb008508be352851b0aaa12c455a8a771636017c0f985590aae147428f83091dd607bc14685810e322c240d1822f1dea1e8c3d287350fde08940218b0d04ef1ca427c85e90d65010e2758043080a3acc20c843508ba1314587422f861a0c3c27384eb07160d141a3838d1326263c27a84f709361274402406583a2123402f82dd04de00c40f98527017a072427784ed04ee3bbc0f7828f061201942cd859d045e2ad417782fd16022c7c09b8f2b146e1e8a117c20303a61da417782fd1b1a2dd44b48ba280cb0744246805f03e609dc0f782dd04de149c05e822f07ae0c9c032422f83a2123427684f100be149c05e81c903e63bbc1178025008618440f78309051e0b745898ab5162e026c2cf82ef05bd09de0e8848d05ba09bc0f981cd0a4e02f41c983d7163614040f2831b161209dc49045018ab2155c28e851f142a3bac14687191612068c2e043d7806207cc10182ef05fa2dd42d68ba3026e1da43b88d8d0e863cac2808309142a2b321c9c18704dd0b760e8826f039a149c05e89cf0726175419e818d091a00c40f985570a3a0b7450a8eeb04ca0a3438c870116362c4c55a8b090cf2040c28083d70e791c0628f81f3142a1564775828d0346080c2e08b94867b2c141018b8285bb0c2419e831906362c0416e8b08867b0c24101831906362dd45ca82dd867a0f5c16e448d891a080c1008a92891b29f41038b128727074413781f3039a0e4c77781eb091a0634380831b08651c061eb87030e022c6a381c20115321c06193827712610e4e0e889cf0ab209bc0f981cd0a4e02f42ab851d0a3e0a3c146871903460e4c0f7805f086617040c6848d891a2c122e0c92312560e6448944339612080454643938a3e149c05e828f0ab20a340d181d104de0cac193839304aa06342194393960a0e4c246c201151510ce4778b3f13b10e4e0f984eb160a2b1412882030136040c5c18eb116fe16bc77441d184de07cc29380bd039202bc2aa84eb0a920e4c2be870103a21c0c0e08d690b82123417c8b8917262dfc12c883883a3149c05e83930afa07cc1808433152e2a6c12c8d6903a22a42219c7010602149c05e83930afa09bc0f9820705f200c40578b8917262e0c1788f3508662dc45628b7f038604dc04d805307d213e439287c30f051c0629380bd07261c02381c4ed09e2010476647018afa0c042a4855706c21c02219c55509d61524027874f0866122a2bec1c909de13b430885bd0b350e4e13781f309d617541c9820706020be45d18b8304aa06346b4892709f22e721c9c26f03e60e4c2238255031a0c0454d84eb1ad2249c27c8a90872707cc192c5811dad09be0f98527017a09bc19285810baa2bac1038ed714f50c9629380bd04de07340f981c90aae13bc2768549064a29ec1038aeb06020be42db859b0c221c02192c1c9015e15642ab855509da13c428e851f0a9201043a6805f004a0a3c146822b03821c640d18ae51ad216f4577857d091a09644ea896507262782137c1f3039213bc27684eb00662b54128820304022bac53d8f350baa3ac45598ae90136040c2d781d30ee21d0c05d857d039f18446f241cd8a4e02f413781cf15aa07340f981f504022b6453d85d9059f0a4477741cd8a4e02f41378033039e2b541288703156607343b487710ed61d1c3a18793059e0c9456c41cf839e1c0e293830301790dae0fa8702839f0dac0e742cf8136040c13880590a02035c0d482ce839f09bc29380bd039e0c943ae8af0864b17641488e2f091e00546f441cf84de00cc29380bd039202bc2aa84eb0a92073c0fa81fb03fa2c145898a7d05fa22647588b1f110a1cb458b41cf8c2a07240e78325160a1c9c5624325815e155427784ed09d6152417e83250e4e2c7c58985cf1132166c4428b170b6a1cb6246883916191c9e02c82710206026c12881cd13361da43b883310e8e1d0c4ec80d703521402192c75d1569073e2e4832505de0bf40e78ab515862b4c12881cd1de204dc3b483311b1a276477a8f2b06760dd474782951591073e4e585c91e1e1ddc3b58051039e2c0458f81371dea1d1419d8b09052a3a3a192cb05158a09440e6872d1e1d09be29380bd0c2a072439f82f106020be41378295064a0dac5b88b9315c62e0c59581fd0b920c0c5628f0f0eee014477a833b1d1d0dae12a8228864b082c2a2426f85f20c041788527017a072430a873f0ab2155c28e851f06b614e44eb83250f3e09541378b2f15b22ca455c83d70062063419e87bb0a0109be12a85570ab20d6c1b5826f15c20cf418589d086d72b245ca872703fa34bc450426f831a09bc561833d061624e2137c26f07ae063401882550a021d043a187850f2e0dac167833d03fa2dd23cfcb7117262b8c5c18b7b158a1e7c59549d785223a3a3cfc1370e8b0c2c0fe88a11ad63caa39fc4ef09da173c2db859a8e4f2dec572872715911a0e00a8d5a8afb2bbc2318ae885bf00cc56a8ab5162e2c045898b0d020604dc341846301761cfc3a2879f10520b7c2be8624939f094412a8b048b5b381c0e985ad174500ce019803115a9272e2d285a1163d26d63068ea89357) (ReplayFast.packedGroup 6 0xf5a246c3ef07e212a401143df86ba09721c1c35d0d2e0e0c1cc825d8452092e50e825d049608f412b8c968497329c1258c8c84bb2874518825d16b10e6610c83de87071a5c1ae8241848208a21aec4e706e20fe419886fb0d760e0c1cc835d091a1a7c34d84db169a13da1c1c4e706e21bec18083311c9a0e0c34f869b09b62d3427a438389ce0dc421f8e4d0df60c04716838289cf0dc427344ed87de0fc401184d309d9140605286031e221bfa27ac4f507073ab41c144f789e213d400a800d07ce04c4096829509b6385404944f5814a13c611a89e3046d0ff605283fc89db12a41818659100212aa273c3e70c52023c79c80a90262136c19884e6898b1b9426244e79e72023c00a800d0152024c09644c586020bc46e186fc891b07241ff8e8e89130db447b4487814a3ce223bc56510f511a60d2899088c71a7c2e786a2888f15ac37086b90df910d66428c87047a3222219c405198608ec6654405849e090c660439387de0e4c01143ff8cb2008c563401f803e27ea130c9f304c2311411f8d1084c3095411e8c2c84b309640fe81fb175d09665d38207183909365d48c1903fe30d2120c24d0482096411f826084b3090468682551855090612b825904823092007c01d001e032a1fec03d01950fee1388cc287d3247447c81a512c10e3e37b86f3071d0f5e2f7893286bb02a429c846f06ba08da1ccc50704623c4c098812d002a003426d80928727134c25540d981b225fa1c7c6ab0a590e2e4ef852086ff03a4224436b89a237721b2c4bf07ea11a21aec69f0d36136c5a640a3807a1f3405141ad911206b21a7c2311e2602ac0cd434d8ad6142212fc633091106b60d6834d04be3b821a6cc0b048e30821a3c6330191030e00e800f01850d162b680c8861f1ab46c8430d953a1eac0d0430982fa0d72176c365138d06de2c68592835f258448e81a7119100264ad8009133906b64448ca719fe091461b41ab835e06b40db81ab1305034e17380d307b106de0d781b70359034e292851701a5060611a8801046606042b042df92f636b411942dd921e06cc4aa4277814e20b20d6c1af117e06b446040f7852e016c253812901ed09be2e485c719a903de05480f680e7059c039422f8b022e5a014c1ff04fe00a439c419993fa283c3908a1080c301840cc42258dfe15b406241d38046199c2a1866283a3287411441cf8ab615341fe41cd8dce1ba45f88e6a8287050c47a41c3834a26520dece13001615fa0d8c1a50287069c456413783622302079c3ef00461bb40798655096103660d2890081af06ac45a40bb93f208a205cc0590b9209c42f5409b8352265a04ccdbd02e501962de8e6c80a32f540ff8d1c80870cd41ec403385263c4a018c28f1e2500264d2839912b1000e11480310066000c0e68527017a155c28e8251110a273c56a8b1b0012073c0288b0d008617cc1b88711044d01460e785d515e213ac7588a7d0226226c02a87770efa014439d807508323c6c177800d05fa2c042378757163d010e58d80af09d60fcc06c80430dee2c7c33e84f91381010e2aa85490d2e121c4dd40098a4e02f40188885039a094456a89cf000600240218b0d162613ac37b8e9d163d010e3088b1b039215642ab855509de13b4275851b0a3a147c2dd859b0bbe10342588ab504f2010c0f2828d0e322c240d18065092e2c3c23b8d85001a0dbc2374065934e26fc1cc895e8087103455a84eb0f822684759849708ee2c3a004c25100622c4c29380bd110a184456a89cf0066000c0e681c90ab213bc276851b0a3a147c0218b0106520cd419882fd163e272c00485bb0b36177c0f1853716fa0d340d183d8801304dc0e18b0d09f201943d18ef5067600245be40658e6a1ccc0a183fa80132c341f48b1b08de02640548ab500ca2bc476780590011019658684eb06622c4c2ac85570a36147428f851104220a3453e84450e322c240d1842306fe28844c3404389de13c41a7832905d900c617c85570a922c52001c22904aa0964001888505f22e22001c255000607ec0fa81f30a4e02f4275803100662b541b58a7d139e0bbc17e8b01163e3ac458680d914e100c674b84468007000c018822904aa0be4595403180062b6401881cd167607cc2758af104a2080c1008b3515023ac459885af03a61dcc4148043167201942308b330d2e2e42032caf115b200c42d781d30ee21cd41fb8d9308322cf417e8b2b0c0206343198924808719cc30384630c49000e0f981cd0a4e02f4275826f0062074416e80431e6a17540e7888500ca0804001884d1d620c2406b81bd01721dc45688ba10e86026c08184630175035e5cf82ef05fa16bc5bb838f174902e62758eb10b5206f433986070ee21dcc3a188290c4a118c4328aca80072a6453c8a970136040c13c82ef05fa06f433980b915122a6c3b4876b0d4a1d1c6c687930006035c0d482d480cb17540e7888503e63cd401884eb16362ad4081827900ca209c3b887970f462c5c339860705aa08945868eb105de0bf44d58b1f026e3bd4795833b06ea0c24219828d1029089606c85a70c49073e0e484ef09da073a032c103013600c40e484ef09da1d0c39a8065161a03646c980bb163e22142dc86110b35036622e846108c62c3c58b86970c221e72032c7490e8609e4081809b039213bc27684eb1d6216d453e859b00a6))) (q (ReplayFast.packedGroup 6 0x3c8c23442318dc62f4a0bdce390d761afc36f85770ff218cc2b6885f1ce62fac28e8db306b21154782856102f608c224ac38912e9124e26c8dea886b18ac31844338962008a060c0bf018110163b18a5287570eac6b043df93f2266a1e9c133007a04c2126c9c7049a26ca1b9ca130e3a28421aec65504dd09f638e88a284df039426984ad10421574784424d8e3a27220dcc3330011067621981f503ee07fa0b4c6e51b3e153c1af416582ca05a41278251188905a67508d2282cb32e46558255182903ee7658f3a81bb128406e824307bd03762028cb0805325ac775812c80130dc40048029008e0fe404fc33103ad013619888f28053002406e883f06ba0cc41148c9503720674026809f0d4200a462581250f561542014c35d0372067419380dd00120cc4114883f192a013404f86a1191a092c0f380cf01f600ac09983e700ae00f457d862f003e032c1eb8015003a194c56380930dc6111c20c80a7080e053c37a8ca118d600a4655409f95fa2be41ae824b0c5e0c9c26d84d30d26049c09589b11c0a32a41f38c4b177a076465083730846027c4bd89de813f296c4828a2714aa1c1c0b28169093a1fec3d68316809b0d740dc819d01ba00241988229049618bc64a883f013e2ef402684db1c0a0f4c650404d833a06e406e80090662013411440fb84ca09f44fa8434809b0d7441f8c95049618bc04f8bbd04de32341f381331e7a268c47c89b90446059c22189ad18d60124746804d1b3d027e1ae8c8d192a0c9c07f812b024a0f9c3508c4b0daa027c47c84350b9203ec0d2891c833b06e406e835d064e00241988229192a0f5433580ff033a0934095812507ce1a8462486d5086a07f41c9c271072509360ce835d01ba20fc0048331045232540dc83d50cd603fc5dd8207049a124c1388c4901422eec47c8167105a31a2249c2070925093606e835d064e00241988229192a06740dc8bbb040e20fc125862f049a131a0cec35d01ba20fc0048327066208a464a824b0c5e06e412683d50cd603fc11e819d177e081c24a84c7886a131c26d89b8898f1a8436a8e90892b081c13384939aea06fa0cecc9507aa19ac07f812b024a0f9c350819d189a151421a8e99072735d4450424d88323814126823d195e10742118cb102562efa126cc91083a108c250812b177506e61ae80dd001208a4125862f192a20fc0dc824f0476093420c8e051a0e107421184a102562f32126c32701ba00241988229037208ec127835d192a19ac12684db0d420e4c21986d507cd0e4e10185a501fe227440b8d7b114231540928bcd070700b412c424d81ba0d741988229192a06e410189b8837303741ae832700120cc41148c95049618bc41f824d037207fc1c184db1c0a0e4c1e9c42313710e4e68c824319f10e0e1ae832701ba00241988229037207fc0168c95049a1694125862f107e19ac07f86a104de096421985d903de0d0e0058015019509be20c842508463814695425980aa172472e41b9864e0d7464a824d0b4a092c317883f07aa19ac07f806d025604941f386a10a8a10cc2e48259094233d45a28b4118a623e44d4815104de17b4761881f103a1d9c3f78809098e1c8c24a80d50db2151c0dc8751092509be20c841d1c0a33e212cc5a50486315c1ef880b083210747028d18849b07e4102843303fe04ac77583e705361a820ffcbd504862f2a05cc5a10dae02e20cecc4d193a09ac647418d98f608ec63c400986ba002405d404b9a1e09e462a400986620022015c3f1072500261fc81d70082002418086fb00271a4c09a400987f2075c020800b00260022014c6d70d6d004e1f38e230259002606e83f903ae012c0208013001a002c6b4822907f207141ae80ff06020bc41a6826100120994151805700560e0c13780288057063472f4009869a0d74130883f01fe00242e28029031a271c12c82ab126e02dc504402984c20e0c0ff802b005221cc4e1400986ba098435084d30d360c9c07f86e30a5a1bf43558d970a9e14a41af8009033a015c1a1838304de07fc0158223135900ae5e58cf918ee390401541ff870609340148bcb03fe3302014c029049234621c1ccfd186a00a469643438556271c0c6c6d7031a08fc12a8d0a831b3a0c11e8c28801303f4004818d04b21abc4d1418d87a608fc12a8d051a161b5c4b8400987a60d0c004802919ea31dc679818d104500a61248bd51a42332c68e8423005100261268009186103761c184e701b914465e68d0f09ef226c66144f59756310c44d8c1a8953083c25444e79db20e6409a40dd86ba037405d44a98baa386a202c4a1047a328a06ec33101b90f7e684823b1a3503761ae822907be1a443198383064e10141f384e7095232746448c8f04ce015c1eb82a501ba04944168bbf09ea31b2254c4a90476144c661827303ea015c1f444a999ea3484665827f00ae0f5c15280dd024a20b45ea8c7b03ee12a2202c38307be18cc3488229080a0d7419383e709ce10d427b8c8d195209fc02b83d7054a0374092882d177a31ac0c4816711e113de21a823d193209cc02b83d7054a0374092882d177631a427ac1fb0953059c47c440586ba0c9c121824f0a260f9c27384f5080a393425483e889eb090c289824f07ce139c20284a9123a0d9c4d644e78baa213470d8132895307640fb8bcb1c060a94629828700ae) (q (ReplayFast.packedGroup 6 0xb2616482ca807f05bc01f440180be08541bb438b8536074a1c1c5d90c2a129c29c82e110ae19a21c0c21703ad013e6d7804e86fb084c79a437b8d2e1392017c02f0b46225c72d8ed286ef00f40958b248283226c74a814086eb19b47684369825202421aec5d50bfd0c5e2dd8e04859b16dc2ff42cb892e253a15eca2313fa076c4d940718a5e01c215bc2cb1366293415b89fc8473291452583f5148106d634188aa836716941c141598a9e15341e38158835306cc0d4892f06ea24b20d9c93f12620e2449d41a986ee0df449c417982f224c416688b082f30af415d88b282b33804389414387620f9a09bc143034a04da0a5c4cd08a6389c6e440e194860fd452340c182b2030201cc1b30071026e0b083c50da229fa04cc453099a03840a540398dce06a404c803906d2259a04cc09906560c5a04cc1a9062e0cd401c83170a0a26442b3809b133206d4460817910d2219c4b080990e42265432b8b0b1d121b846f8898b131a1a7c26d83bf1311026601c899902f2026c390809882f30c5c19a803912f225bc1be83d512c20acc0ed89df02f20f24666417986de332a04cc9991bbe265201cc09b0e3a00e203ec1470ddd00e601c831700fa06d44ed809b07720e0203ec1570136229c45481b511d62f7c11c80e30a9e15740bc8dbd013229bc2b3833513921c84539849308d2378453184c714d100e61148317071601f41bd8317066a00e2122c60b00aa173413f81e183c23a543214039862e00e478183d517b6055c1a783690136091467a87210332088c51d424581362f6c4ef82fb05fa33b4300824519ae1b5c66942458e4219ca01ccbdb062e055c1a7836906ba3c0c28289df00723aec67a8ccb19de170201cc3171e06277c0ab834f0a0a1b7c1ae8bdb0a060bbc17d82fd05f231d467682450b8230646648cd718e2100401c8cce8a07277c36f809b17b60c5c17782fb05fa31d46798ced18ee140c6818e410a9200e47a48cf88b83121404d85df0b82268c5058a0d077e28122e0c2231436076c4d64245830e02dc12285df18cd152604d8c03184630b436b80391852309c5d68f248a07061c05b85df18dd0dee50982ad0b820dec0ab834f07aa0cac1e58cf680fb026c4e68f19066a27341c5862514d222a4453817d1e3a055c5ef809b139204e46de802500fa051c5378ced0ace296c1df8a6309b2030409a438b836a23ac0ab89cd069e3c0c0da833511ae234c46c8223071623221c2c0b10709131e52d83bf8a6217a41fa84b50fa10e0639088e6862f0f541ec809b0e3a0c5c781891084c702dc30f8262862f1ba41df8dcf122224341dc890110ba216c1b4854907aa23f4156822306ba242436f817b120e0ce46eb8905098e1f9407683170c72033c38885290d9e37c40cd834f0aba0e02263c4b5016e15a43c587db04c6119c30e83f511f6131a1dfcdcf06d2244428186eb077e23fc0be833b11fa39e4156837d0d651ba6390809a8dcf1c7404d44858ace15a452e43298d5a2daa186c329061910d621a84848b5b16b446f41418b9a3d0a01cc0390281019e1d78066863b147c18e46e1837220ba2c3c3ef0b0d1b6609287cc8d73159c42446b7805e2112355c0631c451266327864b0caa008c2cd4037806e3aba0a0c5ab0281019e1e0806686f70dec24c462b838e20c22cbc4d11a4914ee24b828711150b761e381cc82970304097409b85ba026c2828a6c813314ec0a58bd701320bd45e74317889a1aaa04cc15717be02620e7c56b09b218cc6e881cf08c61b8470742218d921b743d387b110960c5c1a582210e15161e2c385970c551ace68b8ccd05fa0be417782fb03b634a464f8d1318fa3bd43e58f28889f0fbc1f88432839b0734227422183b2088476d415d81ca28641e9815c8d5f008c269848c845b0ffc11646ab896a379a352c2910cd11a166cb85568cf308cc0e846739456283c0ed89c48bbf281c51481db137512ae25580228b8328fc509822313d515be2b78e0c893f153c6d0409b81360da44f443818a9e157c7a386f88137177c33985710b82159c1ea88a5114628b43648381036a0b7404d88e902ae089c33c8a3d02ea1b743428373079637e46b081a10abe051c37780e514b2299c63a849f14c11a1645188a509d237ac24980e30966134c26d8f1f14c204b45338a59089a02bc1fa8e168cf30f8c2e082dd013628b41b783bb1e820dcc19a89c712d63342339c5c114e9198e29e8d368c6302c4617462b87fe0fc47188022870b02dc471437b870a0dec4fb462581ca3d022f7c56d1c1d17b62b68bf48bd7102c25a87e3198d17062e085df86560b722e4c6bf0c6a36422e2c56d0dbe3a7c37f86fd0c5a2f2479d45c18b82026a174c6bb05d1170616e81b511d2276c50889cd147a28b40ab834f13d2088c19a838b138d16b62d688ec8b6b102c25a87f28b5b0aec16688d48383070411a459398ae363c67a458d830e31ea2bfc0a3102605ca079c3f101e515663428d1a8aaf19840118bf08aab15640cd454987aa20422a3c2fb18ed0c3e319830e8a8729b438e8a6e81bf29ac53687210a4d01ae06f806a8a4f0024525451d843e139e17c8b14898f002452581b3121512b60fa8cb0894314f40438b1c893b374c099446989a62db222ac98109c10d662a5855b0df90026199890b12a20d6400488e486b329b4535871b14de) (ReplayFast.packedGroup 6 0x7d40fe8cb287bb32241018ce087b70dcc4fe439f8b6e08646bc439d99be117c66e43879a12099c66f437d874e14e21bac1d10c2a398433c435b8d0e1a346a2433f8d0e1a2c6a442c5858a1fa4160899e834735f40d1433b85e20c04765431f802a08d218ec681091d0c6607c8dfd0a7109ae1358c5504ce313a135c26b07f50486090811318790b362e782cc862719a45f1810f17610b566448c4d196602e465c42d18c2a176435242c980822a3a0f0c5cd03c10afe6218273183509b61e18b8084a70f8c4a1400380062aaa100cb99044d00165d5811b000904260848bab02062ec2084c10902262fea0efc11317d100be01781bd86021bea0c9c20703f633820aacb9316fe13e45714001979a2fa45e2826705a21e543c88d771ada000206dc11d01b502462ea831d063e10ba025c04b04da09ac63140759a1609b46a5402f8bbe00bc0f980751a3e348433781df02aa02446658e991a3a094c5af8b61012a00f402e85d1087638cc2ff415583be01d468f8d210cde08042ef409183be017c0de85df007a01d45af8b61005e07cc0e880a503920234048853d0992008c01281550bba3bbc147828d032506f603a8d1f1a4219bc12981df03a2177c05281bc83bf01d45ea807503a2327401781f71996081468e807303e62d842ea831d1e6a064e62b8d1703420f9c1ee819280eb177c2d1807503be0806095825283bf177c01e881b03a101d611481d1005e014c12c80cf040201cc0f986b10baa0c7420682bf197631340d081de808b177c22e85a308f2011465a8cb7189a32bc03a85a7059225b2022c5a303ea33946718c4f00ea0114164c829021a0f8c3cc82d484b309645df820719650966101820117c9077e1f3819383262452029c33f040207d45e2402f805e077c68f8d2117aa19bc16483130d3e346c12c80528627177c3d781d08593177c01e884703a1096636c85de83bf168c0ef82538d3e254a0efc5df005e074411481df0f5e2efa0efc5df03a2094c3d78be6837b00f409580c4819f2efc1298be680eb09cc13c8c4e80e70a3440740378e22176c0f8402f805e1a7c01b8d1b1a3e3484338895280a70b2462b4037805e1a7c2d18952805f00dc017845d193a347c69086070cde16a4753877310521882018c3ef086500be01b85df08fa11cc23c845d00a608a4018866d00e632cc657802f189901ce12984e51a9200bc69f40538b4600dc2ef847d08e611e422e82290cda00c40398cb5195e313430385a70212014c644889b0eee2034310405380ea014a039c22904a61394084827900e6338c2e0889a80e701cc03ac4d90ce501ce0848053842622ba018c2290cda1ac42d184b303a2177c052812700a62c1465a80310c0e32243128459092206f2029c2290cda1ac42d181d10bbe0294016825317122e2c5c38d3f0b5e00c4671889b08b21ddc24887c507ee106c21081bd11361dec3de8273019e08a42ef80a50526189465d860508a218fc1ed82371bce0cec3f3839f073a054c18987fc806300c475b853b02fa3652022c5a912d900de2ef81d106fa08a401b848d0cee011468d8c9d1a3e348468e8425005a16a41ba8819103e1f1439d86b71a32012473f80ff04b201d4167805300e6315a022c677091a19b40228cb5196632c4303859f0b8e10947698817103235ec40387c511361adc1678caf009201cc6268279092e1912039c1c900623adc3118063000e185c18c831b06b5011601682531a8a352409084250b4a3b4c12c881f059e1cec44b84e50062188c18c831b070d00de0e885df014a00dc64e8d1f1a42347401685a90192049c62b8053008a01cc40f40458b8e0dd479b84190846140c6914037845207442ef80a50b4619b401b8cb3098e31340178853195d00de11485df03a2094c6a485a50b8e00dc630810904f200bc69f83e305ae1e540ef8ed3106e10642df8d4e805f108c01740378b4a094c0938e7f008a01246408d3f084600dc769453b851e37b2281c5bf1a310df60e885df014a140c34f86830bbe140c1be822900aa1a7c2d1866d11361df439d86cd04a6181c658853b0d663132366cd45196a048401680750832107c7a48d3e8d6709cc11481d10c0e189449a437d8bbe140c34f81d1014a0df4341cd1b1a3e348433880cb1296012422f8d1886fb177c28181d104520b3c1be86690b461a7c03682130266232a339c213123d19a6090810918b9177e75682288a070744052850300aa177c64e8d21005a19a22efc5df0a0519b66a68253196d19a62638c570c873b3c3be80738e76032441680ff00e631ea312c5cd04ca0a4c7648779197514560e485151e21177e2d184c703b307642ef8c610d9a353408485c11d9d177e1148253196e313444d8273021217066bd879107c60b5a22cc22903a217046a6889b04e605043bf86050f7e08d422c82930e1232ea2e0c253196e181c0a042cf859e32222d1c6870cfa35322a6c6e30449152645b893505722512281c1d10452140c64e8cb71912084c2068c4d04f224641468cbb07b60f9c48d450384521ac40e882cf0426175420684e50a060a3465d831d07ce06840c983dd12b9140e2ea834303d9139662b825318c1131e09380c8859f332c1298ce2842b173c10a82ce86d316f4020838085d716c40e48ae700be21341b4803d0c06001c1754369842a3cd2165c05b06d1))))) (q (q (q (ReplayFast.packedGroup 6 0x332c343802f007200ec0f98219023a00b20a6c1bd043d044610e803a814b02946b3400f80760cc400740c58ac221d40558d5a801f003c06240f7898e236a06dc0db0299003e00780f7022204ac11285be82231bec01d81110602087a088c0f7001e089c36f86ff0ada1bec1598bad1c66355c0888aa103460254112812709a207f401181990cb605e20d1c6df0dfe15b455086fb008e00bc2a580390566225469986bb1b4e186c2ab81fd04e1044615981d10b7e025430a85230d4e1c4c14a8e2c81ef003c11386df0571033e15f8d751756226c621400f801e03160de85de80ab04445ea402780aa0782007c1bd01ee00ec00784330d45003e07b81d109da0294159803b0be617dc21a800f034636d434f812703a2029411481f3019e03140138c568347029428a86151c5a08dc2cd82950df6143c354402780aa032c01386431a4103de19f81bd008b1a6c351803b03a2087c052803d1b6e03dc265802303a20acc2878045052a068c173433f8076086419f410b8216346a19fc1d1014a10d406440db81b6041c62b40cf819e2f52143c28710550b3e4678039116109c649a803913fd09ae45b803911b908961ad85591a3d07f613588cc808b177c0e8841b007a02943728224807700ec0fe8045138a08c619f842f1a3d04460888c2e805b332c67182cf005a32220fec03b008a07f404a85cf1d2502562d180951a3d07f65cc875283b3210c1264045837a0112062c5df0cd61a7c09381d8808b00ec02281b903a203142ef402d805a2f02062c5c1019101162cf802e807708c4665845f0462338c0fe80450c022e4421b839d19ba00ec18082ff05e2339c639857319b100ee67185a70c0210646658687059e322401d80c507ed08c6118827108bf06f41ee42719a3a06f474c4231837a07f4022802f0bbe2cb411881f5196a1a1c100860108be049404383e7189a09c448680570385117e300843d160a00f402e8f168463177c64e86fb0c02106421b8d191a3e16a401d8b911a36117c1fb87c70fda1cd4413843d16be00f42d987a11af21744690805d1e5a03fc092871f09c907f6118858c80a301440fe81fb17c90b2e1658c7a812b19bc6904045805e011404a8ccb0c0e184c35183dd0256306c0c382ff18e5184e30380951db20b3c1144607812a163666581bd00a502560de8045046202540fa83dd0bbe04ac65881d10d3e185423180a5196a00bc01c8ee30b1a32ba04ac02f0c0e34743518e9902560252303c1bd03a2177c095869f0c2a346c23180a51a3e00bc01c8ee31a32163622f858d0bbb3ce41f3458d814a10d452242cb830e30ba118c1bd03ed031639a88270c4d01160de8044812b30bc17f858c808b177c0e880a50596332c1678053007a031404a85df00a600f402283dc812b2cb42ef82cb1996014c01e805d16560f7404a85d119be07442ef80a500a600f406282b30246216411842cb8bbe07440528dd903ed011626a82cb0d2a01120fbc05303ee3272263c4c717f6041c5d545cd8e12285a2e3c03913f917062b684890a0116fe526803912a516161e382e6886b2f4c5ec8f10846308c45e9856d0b0a2f0c2ad84348b5f27f401c89328b4b24742cfc039136515262ec8aaf03da005442b8d5a8a07337c684827f1a8d114e2298d72899f133c2814451979a11445f4453b899e34f4281c42517c1133e20e841f17c9131e08081111761125e6218c1b04fe3092247ccb7189a0a24656447d83d207ac00a8aac88f31c447518f0a88e7357c785871488a309fc5e2428188a20a04672827b1a1d11466828d3904fe336a1cfc53d03550a162a084cf1e410a061428281198507e614a81cc821309941488ccb1d320164415402f8212347c01781f908a20e7c4a9445d84322e62228c6fb005e074430a810903f2347c15989530cfe34742e78e330d76148a1cfc67f073e34720fbc1f717a910be33f8d1c86e7008c0bc41f9837a11442178109056600bc0e885df193a029422e86530cb20a44011891d199606e40fc81f71a3a2f54719837288bb07442ef80a502123274228842f005e106c48e81b917b20314005803d17aa08140fb8d1d12c6332a22cc0471c251146198842f805e1bec1fd82b3085d047e08f8bd48217042c62b44238202315a084c109067e108c4a944338bbe04ac10f44238df60acc0178423085f192c32a864f004634ca211c3fb037222d4198891d04a70b041144109821238cc01786fb0566094c35d855684a700bc2e782530df61e84210c331044d0fee4a182bb92aa1c744ab425385660424129802e856707140e481d084a71964011864d0b9e05e669986fa8213042401785cf0df61e84198895312660aec4a14109821206e41294109805e173c1598e93056605e41fd8b730ada00bc6d6841b041e086c20d88b5021209042108932821314e4716810887f700bc15985cf0cca21e4309824105730d1437f42b3856622d448e82b512650ace198802f0d2a38cc2e782b30572192c32a8553116a0fec0e88241038a086c0238313014215321fdce330b9e07246d983190626086c2ef80a506e700f42a642b987f6250c15c83728837074430a867882f305e42a44093802a003404942b38836354415c82b3115d10860238e2d018a0284135415582aa0022002c1210009106e498891b056a22ca1fdc8b911761c7445943dd87ba) (q (ReplayFast.packedGroup 6 0x9cc01c80cf985e033c60d41fb8c66011c6d341d5801e08a42de88f303ae09340208273185e306c0fd8baa835708fc66540e9845203a41ed81b5055a1fa446d40e980220064154864901d1047608e8baa81d307140ea833505fe0bc40d58bcf01d10ad611483fb04e600e46178bab0242236a159c0471e9d0aa600788f3049a08a41fd827300721db461742819ca6243a139c3fb0c6600e405b8a4484cb236c118c03907f500461328010814b330c1398d0e8023004405d80a5001e08c40fb8227024e04942bb874b0dbe210c10f80650a2e14a429285fd088236bc2034231802208c473d82808513290425a8a4885031abc05d800f1086007c6f841bd801e07f415281bc8463004405d80a5001e18cc1148019024e049435080dd0bf20c5c11883db036a11441568a41083e33741398d408463003c05d80110032049c05286a10bf217cc31986af01ce007c0bfc00f0c660c5c296844707f600e45228a41149218ec525401983fa0a941ed4011802205fc05d800f003209fc102847508fe08c40fe828101420ecc20a4231801e02ec23f848d108618b431a82291b6603741188882803300440bf874b0aee02ec00781f70142215436f88430a4a0814316863509063b9c00c819701e909fe1d882a28023003c3198010823f048c08f401182fe02ec00788430022031c6f8417f82fe099619880a482ff05fc11342318cf61a34690420d868e02ea0bfc1a30175033622a817f0a96156c066417f8c6e183c22a40a582fe02ec118820d014a268c0fe81b5024e099428140a5841a05fc05282a307620bb2132c68d138908de5828b5f047602f2118c17f046208dc11442599be2210a11bc9a311920abc0da4231814a05fc151820f84ca015c1998ebe82ff083405d805302fe04ac092819d03fa0a941188d210d1a283a0bfc0bb00a600f4085820d014a003c02e820f0216014c596858909e62e4411b85d3033a05fc5628b5f171e12bc435420f92ee0ddc107423789e6180421e85d0846319ec507422597222afa10ace5111d10836052820d001d083e15282a3075e25dc050854101ea10f421884c91d01083631981b9040b032405d40a58b4a0294100810a83ef07f4152819883c307f40cc40a5814a0f7c0f086af001e18a431780e190de03820e8c1d10451078600786330c5218bc063801101c107463f482ad118903861268db303b10296007810b0d2e123407080a503fa0f6c0dec84310fa37c20dacccb19ea09fc69040e181c216920d1c347001d067668d84ad19bd042e1ee8ccb1d323472029c1f700a6332a070c00f054a0296319822913f2028405281251b6d02960fb819d1911025608c88b4805f017c0b6832f02e226da00dc28d0369003e0de802f0036003c0e880e1012a0294148837481c30744017800f02160cc40a180e082170744017801b001e0cc407bc75301a201cc1f3828d0edd03462ea8e92805f006c007802f04620344107820081a3003c01780950462006c0e880a504260342017c01b005e00e452640e181a22d8c1d6881481a30a442a440a58bb20a4443c404b8096164a045ca0f0ea6239c15a859280ef017c0458df480e7096464e8bd5040a347200dc07700e6006c00780a50416074414882130d46134c1ba82d080ef003c03b820b014b003c039801b0a8a0f9a03bc00f00e6006c2ef81d100ee1a8c19882910bb207b42a483cd09960b4203bc69504260a4459b8549079a114c1684073801e1a6c34f85d500ee083c2db80d1001e1a6c00d80730d3601dc2db800f041e175434f801b04820c9c51285ff09aa0f3203bc69b0036003c0e8807380e60f9a034c2891a2d006e03b801b0cae003c18e81a2803701a400d86a3001e01dc05284d305a20382052c01b0d46003c03b81a302160e0c034802f0072078410680a501ed078600780770eea177a0d1c00f01c201a2085c06900ee003c14880e184160742034c00f00ee17640e380690caa192c1b94069801e01dc3d5801b0d461764017803900d2090414882d11dde134c07b406980361a8c00780770bb201a414882d103da132c26983cc80d306f40e8401b8036084c007401b80ee1a540178039001e1eac00d8241042a04bc07b401b801e01dc3d581c70036195c59b8ef70a9201a432381d10b6e126427780e10599006e03b8695001e17640e3810b05220b4459b8d730036152c204410b801e01dc3d586950bb2042c7778133001e042c59b801b002a01dc2ec81d1008e38cc0e3854c821738cc0078077038e0ffc35d86fa81230c4c0858bd480ef003c34d869f0baa01dc2ef820f0b6e034400782410bbe083c79a802f007203dc107843b0082287a03bc00f0d36084c34d8e330d3e01dc26d835d001d01de007869b042601dc007802f00721a6c34f8f350802068a03bc00f0d361a7c2ea81d1041e16dc068869b001e07441078077038e17542db8ab10d3e078404884a883c31a6c007869f080200bc01c81a381b6236a0bcc54910f1053614485cc822316042c1831f03d9038615483d881170cbc77540458da2277a01dc855044d00b62b68488801f00ec198803b005a003c10b85de801f00b40078ce319961a1c01780390076011411386df0df61bfc2b6856b148e037c5c68cdd073a0384095808b0f510116016803b02221a8c095821700890446088802d807605340078bc519c6) (ReplayFast.packedGroup 6 0xffc277862f03921b8c1148633043e042c335805900fe01e41fe8ef31822001c04ec6f504e60172003c1c90f0e001c38b4059821a08a41328e57016a01560748bfa8067000400786910062087c019889104fa229a019c00f0c660434114869301ba02ec32c862f07fe111c44f83fb019200e4721828880630004007869101390006000800f0c2200cc0188b6316d20ec4119403180661d2c2bb8001001e015401888551d5615b436f80a5077a1e1a02ac033001e000442a80590152015202cc033001e000408a81f3089e18440e488430d961b3c6d982291aaa019471985b907fa016460841158062080408585a480b3016436b81648063003c00080310065041634b8130819f315c0828d1a8063072412c885500420fc4018805585262f7201ac08507b100ce0078001006a16f402a80331d5615b419880ce806b01541988034814b184408a8b7c806b00d4085803305d9016660880270b3a16e40b280a5021e332c6908c5700b20a1a087c25105a903a6617810f18790176052816480ab089c019c00f006a19ac019805501fe1a8426c81b900ba085c0078001006a19ac019805501fe1a8426c81b900ba07cc55082a880bb16f411488f303ae0104028805d1239015607483310066000400780e9042e0152086ca4514c61c74530405584ca18cc77f8055027e0472074c001001e00cc2de861103ae003423780e91e721312074c0350066003c2de81d7008201442d24033801e18cc01940b9822e108a052cc2f183602e45fd4033806a0294350800f00020cc410f810b045219ac01980ff025604a460883fb04e600e46178c1b07262fea019c21f0452395c01983fb04e630bc15f82e70b8e0eec408403384ca087c72b82290c222da40198273185e04345fd40a5801e00d405281b9000225cc114810b119203a448e80b1185e0afc21f89a281d3003c000861116d2083c11940a5806a0276085824c80bb00e404e89ae806b000400780350b620174052856d044e0864067c1d7001a11bc1808d9e814b18cc007405d8002003c01a8ed91d561a5c02e8aa1026901760078001006a3aac2d886971dfe01741ea8ed9022619ac11480a503e6033c1c288b4814b003c30881d7001a3ce4262846e80bb1a5c76c80a4806b03a410e8035001e16c400086110c6e15b4074817f12e6017405682250c01040e08d810318b900d6074821d0069020e1d083a90465017630885dc806b003c319800f0d2e12340bf80e90002064c00782290c2206e472b80f51de6100c34b81c9036a1064218843d1dfa020c02e852b0d4e059401a891d119202c46178123187900d67978121033a00d423085ab07ee1f243b2812102c60f540b78119180206ea0dac1b91e6613c20c9c1b90c223cc4278417f81d208740078227045218cc0748001049a0ff41398121985e306c0fa8c0c81eb2c145af8251155503a607480f500a606d208ac6e5030103d6074833101e9044e08981151a3604845f14115822a046c5ea413f822e015207ac00f00a603a400081b9119203d41f34113985e04845d540f58c22023c79c80a9098d03a600782270d2e014c12685f30bf203a409a800f044e00040e4864915ce04cc073817e81d3003c052c2270c66032415a402783be009a028c05101d2332a04ec0b7019d004602087b7001d000600880010082003c2de8380804f348433a8d1c803324340e189528007000c5af40018022003c09f81bf0e0a091407481df013a03fc00c83d5009a03d40004019813a04fc0df8705048a077c07480190022003c0fb88430d961b3c08981bd014a210c382800f002216f40e2819901ce008c6d980270451044e2de81c5008e049c180848d0bde369a04ec09d066206fc04e827f027e1c1412280e90022003c47980a51345027609f81bf0e0a09140ef80e9003200440fb845904d606f40c9811308a22f3404e8be4848b332c67a8d2117aa34740288675048906fe09f8019044e06fc07481b483bf19f43458d4a800303a400080ce81d3014407441bf844e332c02881b586620bb209fc0190022117409f40f581ea19f4687823f188504fe00c8011027e0864176413f801e004400c813f073207cc300813509ae1caa052c0a50451064e0ef8c42828308fc5e6413f8022086400c800f00222e6447982ed042a094c02a40e983262f1204ec09d047e04fa00cc019037203a2000c2d900021e546bb814119ca343c6a58267037d06ae6038c3b09f231120a0c2d309ed03d605282d70f2a35dc27a823f0a2103a60748331003103a6074800f00220a940da80190cd616f411481d7014a002c0068041035623244d1891d05460ebc05880f5185e12440a041ab80a2371c0d58cc28283310c60d8c251756182c0a04005800a2f5461781151a3503a60078697002206d400c82291db2029415c80e911a60a8c1d782b28573232448e80050c610ace07488b5066604da152c1fd054a268c07488d2836b0064007804d002100660078011038a00640da86af04b1009e11f86051986343c0138bcc837b310c60d8c25048a2eaa0dac00f002200640da82b3038a210c1148df1014a008c44080f10c1106d600c844f037903a647985bd0452075c160804119962f546178051022a1a5c68d40198022003c00c80e901fe07540f981fb0552086c09486a0814b06d424b823f01490aa6114866b07f6))) (q (ReplayFast.packedGroup 6 0xc00286df001e000430680b9006a2b9c02e8103043e1b6409f405d80ba15b400180050aee1b7c00782290002183402980b9006a2b9c11b80a70906199c06180e50bf6066408487e9199633d413d8d170e1e01840cb839f1b95039624080e507b217ec29e85968187003c000860d0cce358c2fd4035801e000430680050dbe000c05c80c3043e1b6400780010c1a014c00286df0172030c10f805d0c6a033c15083c7006a1612061c00300ba003c00286df0002120401880c3053e1c4c2fd85170a4a3a12061c05d0ada000c00285770dbe003c11480010c1a02e431a80cf046e029c24182a1077a0f1c061800f0062399c2fd40cf8cc2008c0e481f880bb046c00180cf00a600c402e81990212380c0078ae7023e01fa02ec11b00a6000c02e800e8237033c00780010c1a001436f80030172048410f8e030006087c72b8053000a161415040cf801e00043068053000a1b7c00180b90062033c0908103043e04940a18270819f03fc00780010c1a001436f80b9006207cc33081210206087c06780890246346c66f8d4318ba0f8c1c9411980721c844aa40b9838a3aa42b686fd050634ca018c00f000611fc0298005000200c42708e590cc2017657381e08063003c000860d000611fc754812b17e6087a001c05d0176000418180030062014c003810880bb000c01880530212044c10d814a800700c402e80050dbe014c2bb800f0002183400181191cb20424263837b01721bf42dc8e088173042437a80b9185e3a0c2d640038062017400286df00a615dc00780010c1a07142de8e090ada11c408d80231b661c4c0018199021207f43f480f916be065c2b0411b800a1b7c000800f1c1215b437e80530aee183432e84a70f1206040f04031800200c405d811b02ab0c0c098403182360174029800f0002183401886670b9e052e08185be8247295c52f84b514c901fe1c38d1a8063000400780050dbe017402981990236197401880e5006a04d2018c1c5006204bc0fe807f1d5615f42b6814b1d1d046e02e80050dbe15dc00780010c1a046c33385cf024604644f7821e8247001436f8001001e183402e811b0cce175c38985cf00a6066400181fd0252274c08ec56d0a39000e36f8eab0ada11c437e80c5060a000a08dc05d00a6066400286df001e000432e84cd094e13440fe85fb1d56087c042807f02361c4c29481a107b1046e0078053033207f475580050dbe00043068e091d1e08d42dc8351003a2d741834119817615b411480f50301017602980050002003c330865f00ba042408d84e10232001c14f810e8237197c330860d0c6a046c08781d3039202ea08dc66100460a5405d81c50b89042613588db0e4223a202ec001000a198432f800f0c1a042408d810f0176072414b81d31c6616e4114810300b9046e14f813082130004002865f0cc2003c30681090176072414a81d30c6a27bc0324109800200143308023001e07142de85c51c1102fe0b680ba80a70cc4091811d0236001400780010dbe15b437e8053017e2adc08181628187030c0c140bf8c1a0b7c79188f302a9014e00286df0246003c11480010c1a0b7c6d68f230662047408d857702e202ec11b80dd017e120c0c1801700a620940a189a30e5e042a029c0530266271407e81090cba13ca0b8c63511e635a40eb85ed00822dbc097416d87ce0df40984155838a0ed4306815501f219746994123823a003c0008331156e040c0918163821627120aac1fd000e234a0a1c1fd15ce04c209fc1fd141d04860078bf30001047608d8005001e000408e8331027e0f9c23f81210c1a0ecc6e0814302160b7c1ef41438b7a0b7c0eb81fd008201444d1413f866204740078001000a0484091810b1d220ecc0d740c58aee1c34062411d801e0004002811b0242183408e84cd08fe199c2eb8e69066204fc085823307bd04fe000800f0c1a046c08e84cd0cce175c23d800506020f9208ec00f0002046c4e9800f0002001408d81210aee197425384a509a20cc4091810b1d2204744d1870f074e07f45738d5b002a003470e812d012600fc0b681710a5613ac3c481548247003c4da80008243173c19884f2823b07240fe886c8237050c002411981760a5c003410f8c1a07142de81d2819f0a5c09280ba800b00141138331019d040e08181098d1a1a2468e41039a361a2c6a140cf800a00040078ab705da02760858e9700a1015610b8134800f015408180ce800b001c0078005013a16f4020809e80bb30444fc810b00ba059408786d70b42042462b409d801e0004114809d13f21a440858007066206e40078693060608a4464891d0162015208bc63303720322074cd0b047e30fa002c0e9001e00043498691000e01340028051066206e446440e98002003c348821f00a2001c34981b9013a044c464409d800e06e40d14007800e003c0008303013a0da40744115816a3952074c0bb0142049401e8e3a813b003c0008007013a003c0fd8693000a04d4132409d8d22014410f824c800f001c0ea8217000e003c00086930266003c13283470009001e00780010d2600c4003405d82160174608405980722242019c23b1a0d00c61f783f10955001e007822900021a44085866b000e00c45738ef301ea304404e80a4806307f41ed4007801e18cc31780010d2200c4349860d0cb2194c01981c908b6) (q (ReplayFast.packedGroup 6 0xcf45af4053865e2b6a008c001001e001400a897b05da000c10a8007002201e200ac0010422000400181c7001e0054198804101b60992020c657007f113c12c40158006003c00a822702120244263847f09c219840664015800625ec06d821480172e145b08203160d001e26388f300e500160018001038e003c2ea85b1000a00fc3488697089e002c2ff802b000e024447982eb109a10f421882a706420c8c296822909de079c295400b807e003c0028001000618cc00583cd12fa2892005c97d0b6218a4512800b002a075c27880ba807f001400787b9000100ae12c82648053024423f80cc802f016c5ea400584260002001c00f000600a44798005002e00ac573804b007e1a840958073134500fe001802b0002001400786970baa00fa015c017000a00ac0078003005223cc00081c700821a84095807304b200ca020c017000a00ac00780290002010402e82eb0d69010634b884d0265005e002800f000600042ec8693002e00fe7778132806706e4126401780020a440028657001e1a4c34885d90056000c01488f3038e06e42968229049a111c64a80dd00e6101c02f803315b60f0420e83fb07b200e46f18a40800b000c000800500820114002800f000600a447980010c1a1764777803f00e6169400b8e90808300a4007800515ce00042c8805300b100160078003005223cc00280318aee00044bd86df155200c43a5826d10861694100851700e6017c4db40318dbe25ec000800f0c1a0a6c01887131c6616943688aed00e50016114800f000600a4479800101a20014013822705da03dc0338073046e079c0178018807f17642794029805201042278001038e003c12c80290082029c35084db045202740018001001e0194608824d00e6017c01f83fb04e601fc16540658052003c317800300c902e6074820702822eaa053c029020a003a04ec1b9005101e654a80ba80530104001800100f200a4022c045108501e60208003000200a442a826d051a02ec41d88430016176c0f74029844e0104001800100f202741d68028813b01e402080030002003c1768b67009602640688054813318442de81c080ab009c0398eeb0636123c02a8c570406317a03cc001152a01e203fc203181901e6001800f017616f4032ced702590186041847c8083000c000800f0bb20104349812f1dde0a4474b80ba808300040018061001e183405d85bd008201e403285d90cce3bbc772407980c226d405d40658062089a030c5d9052205e2020c0010006003c30683e7002f176436a829b0f35000e00b80410002084c35084db09b2003c001831700c200ac0e3862f04b201e4573860303c60a341168df7088e019403f408580720aea03fcd4118b6346469a83e30e12261203cc00f0002071c00b802b0082096410986a109b61364001831700c208a4105804b00660f6c0f1852d088e0196118823880c306e400b405d8d2e04ca02dcbcd04762efa019ccaf00663462020c0170002003c3498040802f005c000805b0426009c2df405b801e108400b8b6312f63c8c19b8b7d00960f5a018c5d9038e19841c540178002003c21080310422005c573812c802f0004108820b001e18342ec84210062199c36f81c701760a0c00b87130da21b2c0f88d550685005e00081c7050602ec18d88ab002e02641a140318dbe00042ec800f0c1a071c33082910536074c08787130b7638cc31a85170a4a08a464a8211088a137401880dc80b3012c5b3405580aa34840a68d1680ab09e413a8d3880a7071c30685d910fe06dc2cd405184160002020c2110265004e10589f8800b000414d83e7044d000e00082110259000600780030002004c1a34001801e0004001804101760164002404f89722922020c00f0b7a013c02081d7042e013e001800f00021a4c348811300a2013c10f80bb0606001400080030cae004c4618655118e003c3068e8f080a0b7c0e88e451179013e007800100061a4c0028657038a18342a985bd1b66004c32a80530632044c73a80f907660b3c03f8001000a000c32781c5001e1a4c2a985bd1b36004c3488633009e110c29d88e080a7003c2de800100061a4402886930226004c00286570c1a014c46181c103f9014e00280010006003c34981130026195c19882cf00b207f2009c0050002000c32b800f0d220154009805311e62b9c092810b03fa268a029c013000a000400186550cae014c02d806100ba02ea030c003000a003c00086930aa607142de833a80b3183432b823303921a4c2a9864f05d214b2009c05501fe001400080030caa195c00786930d22004c4798ae700b2014433586330452325406e89b307c626ec4de8ccb193a2f5425a81b280b306e40014055800a00040018657001e015402c8ae700c204940fe85ae80c31a4c2a98691043e019473e833a80b3001400080030caa195c007869100a6016410f80bb00f2017629c80a907da03f202cc2170027000c007801300010156000800f00061a4402a804d043e0214092800f0002000c002865715ce07f442883d680ab000c002800f00021a4c02a80be80a7000c00780010d2604c2003c0070876131a01ac05910c1000e0018053001e080404e85a480631a2422184cf14ad000e00286df00a6003c000860d000600c42e7865d0cbe2b9c0cc81fd006a087c08e8ea8806b049479040318062) (ReplayFast.packedGroup 6 0xdc401c80230a0a292c2b384e9008a29441b78a3500ba288c1c686dd0ae205d44ec8361006200bc46d80b100aa2914064805f14821cc452484b90ade1134009816b0eb2200c74387b509f20d2c12382f905fa305202fc3710072294402e8a23008a008c018802f00aa291446d81570a0a292c01a803b0006292432c80f10336153c2ae855f0962149420982ef071e2d9202ac3710072276446d80b10a0a292c52785310ace13a4364836f146a0e3436e857102ea00d401d83610ada18cc02a853d09aa017c420884f0e1618e434c85e10be217d436d86e3061d017e0ab875b0ffe063c225813b0916028c0b9405580720dc44f38a4913b2236c2828a4b149e14c427486c906de28d41c686dd02ea0d845208ec1097a37542f4806f05821f3c3eb842b0f621e041a48311041100be02e8045004600c401c8371149e14145258567006a00ec017849300aa0cd45208a4514920efc4d9403180720dc41b783350061008e022803906e2294402e8a230d920dbc51a838d02ea27641b083d91022240c0a880230b5e01540718a4904421d643ec87f100be292c360856b00c229142b480b71d0e04ec2848d8b07e60a2423340618d820dc401a803b039d017e01c8567027a1ae4743818f07e62914057825e80471b7401c80231e9500c65288a3514460e344ec85af07960af40cf8223006101761b8836f007228d452889d9149e1b14022832b0dba00e41ec8811078216bc7a583910047008c3d9405b8aea3bec71a84d308d2039c28d854b0ab604c41e98eb480b314f401f8cef0b86021c75e80c080ab19641374053834214a457b40519c16210a022c371044d010636f83cf10a900fe29e8087082d006e297801a8077218c01c8892806f288c01c893c806318ac66240238c7219041378a488037054c36484e90ae235640a984e902ee14bc20587fd100a1d8424d81948023004400d8022805f0bec676402b9d1e0d3c2948478805312546dd850a804f0bbc07d401b8cc209b200bce8f08e5000e1fa852f0166000c65281070bd61f6200ac3f5027a1ae43f58e86802715bc3ec8ca480230f0c0e6400f9cca0dfa005c6c71be5001e04d8161078a0c32002cdd70671000e2b28876800300040018005000e003c0088063166e1eac00586a10252103414280ba8017000400280030f56003c022800b044d00461928d7e801f001c0008003000a1eac007828f0532002c00880bb007a02840928e3b00750046002800f1d2e001e00080050006004c6bf85db00c62cdc00887ab001e001c4798014800f000400280030f56004c0228063166e004400780170a6e1aac17f824d07b609a41fd80070595005e29b80ba8027000400180050f56004c13681e5001e0a6400881c70076192400b4013801e001400988f30002000c00887ab00c6386c51285db002b01cc0ec40138002000c00287ab002a079413680110c9200040e3800f0026005e172852c802b000c000828f0176001400785bd00c6289470d858f038e0a640e682ff0b1600443d5822901c20fec05c82ca8027089c008c00100060014005c8d107cd001e1038074800b000410880010006003c0288005000e14dc1064007800601440078001000a004429b80bb024e18cc114801701ba084c3508c9505c2109400586df000d002e6eb800a802314dc05d812704260cb417086a0800b0cc411380050002000c03186df000e0b8401b40078da2398a002c0070002000c14c829d051e003c002803b0426082c35080bb08fe0812002c001000a000a003c00100060a6414e828f000a084c10580bb024e1a8401d400585320f9a001c001000e017c0028003038e003c0088eef166e163c2ec8045002a18cc11480131dde160476b8eeb00be01dc05d87c1065e023200ac02705da022c5b3809900a9004e015810d07b6012c57381148023000410880078022003c00386290c6618bc00280030002005400988f3018e0f3459b81ed00e617640704013802a004400780070c5218bc00280030002131c009804504c90056008800f000e18cc00280030002005457388f3079a2cdc0f680730bb2012c4d140158022003c00382290c5218bc00280030002131c00988c911a60aac0258c571a42018403440138bb227d41728ace8023001c00181a3000e000c00081c7001e131c1988265007e131c001833104ca08a40028001063a004a003c00f00060014008800101a20054263801b000e27d41768dc50b49005608482151b8a277a008c0110006006c00a80db0211006e002800f15ce000c025802911a50056002800f0022000c000860d0bb2199c3328dc51d2222ac1e6847f08a500460028003001e131c4698109042a36b40088b7d009500460008003098e042410a8dc51b5a3a4400d820b0175002e52c8a5b0e3a2902002c005001e005400888f3001616940398003068e00ba008c00f0002071c001800b0022131c00a802f0c660104114824d021a0b0405a8c2e805f003c1138e970061004613280410211002e00a800500060004007800b0022017c0178df500a61a8423f80c8805f00040088015000601e419982c8802300140078015002223cc039800301b62322008c00b002a001400184c7001e18cc464822900e60bfc6b48301069a22d400483850355002e00a800500060004007897b05da0854003805f002223cc6fa800b005e)))) (q (q (ReplayFast.packedGroup 6 0xf9c6008f390152312c08088b4817301641148005008e02bc75689f90c223cc42ee4059800a08a402380af00d627e4756861105be06e402c4095808e08a400280af13f22a5423e40118452011c00280af13f200442ea8a9503d50046114806b04b6011c12a8005015e3ab400881b90d2e328c0c58094802300140238229015e3ab44fc86110b6218dc2b6806b04b6095464382df1dda02e40088f391b3e327c17a8c9b061628ba05ccafb045227e475686110b6218dc2b680a505be08ac03e40b59cbe179c00c406b800a0002034c2290002017c1b38044808f0c0441d8069008e0014006846f0df5011e023800505e2370c6cf4069800a1bec00282ff1ad20d34004822911e60bc40344047800a0bfc6b4822910760c04178800d008e0d3437d8009017211bc034c261016a01a4035887281730e8c5ee8012816b098459381ab18fe08fc63c8d07030e208a03cc6e500f100ae01588c88167185403f401b803603aa007c01b001d009600d8024814f006c12c40a380360b72050c01b02b9027600d83aa8137006c2964099803621c204bc01b01dd024600d8448811b006c371408b803636ca040c01b1aa901fe00d859a80fb0114017805e80f708f45dd4077851a0442032c065045101d65208039128d00ee0e481c5017500863728f0a80370a0c00d803b1e4601d200dc863050619240dc885900ee0db4372801b034e21a200dc5950042006c11a8079874a0c2203bc229005e223203ac97b01e501ce114824105f206b2038c3e1000101be5228039129101b6756824b068a1402035c23d180613e4613406984aa092463b84f919f1019e64a85071821019675685070495018e10a8045034e3c5202fc05f1479018636f802280bf10e451f405d875e014202cc18b00890156040812d026a13445b740538a6613fa028c0510362035c4784051826e245a022c95512ae1c6c4a940419bfe0f442da403f800a3b1c0004025810e33b429e815717be0cd40a38145065600dc012841100d5003e1d7800e806f15e44b585550a7d00be1b8802e806715ec12784f9181d00c615581db072e3332017c367000100ae01982ec80530a540624027800a0fe2011c0051b5d006e2cc8586802f001403d4015800a0b8a009c36d02d100464fc846f1d59001e4b581e902be37ea002c37106de00140098949002200542828951000e005c48b801b0dbe30e401b815316161b0c29489431dbe00fc370894700e2253200dc9411286245c1bc86df125216bc020801b055a088c31c8655129a03541458edf0f1e00fc39b80ed128d005e00a833506e2001c00883b90b5e3c0c01b8005123a277c494836f1282088c0158520802b0014478837112862c8400288f100220dc40038015002200144aa83b9000a24a41b7894106e216bc1118943055a004401582fb05fa39bc10e8e40802b3c0c19c401386de0dc401a800700221b7c0bd80971d120b9a008c00506e20fea003c3710b7e00141b881191285001601c837100261b7c0028007002a025c58582e719d614a401f8011148900560098007000a1b7c1b8836f007228d44ec80350b5e05ec00d8223148a02dc00b803f066a236c17380c9058a005200bc371007227640098007006a0dbc0bd8a45016e28d42d782230022236c17380c9055e00560158c20802300e41b88a41000e00142828a4b0026293c2b3836f0dc229241df8ec0800f00140098371006a00ec0038011002a0b9c0ab83c700fa003a00ac011000e0dc42df8039000a141452585670026293c36f89d906ae00fc0438a490a521c4c4218639053e04cc09684b309ae02bc522861f089a11ac3ed8335106626cc16185e70d1d004600383710b7e00e40098005149e276452085e50022236c17382c7098613ec19a84e313c900461b885bf0072004c0028a4f148217940038505149614c42b384e913b2276c4c18011148a08e405b861f097e0d9470c87dd0da61f4c3fa8191085a13f4524806d02761984028401186e2276c4c18a4f0bca1414525853109d21b7c01a8f010b92292400884bb14461b1c0a9842b00da0bec17782fd1c161a14421400786e200e400980050dbe0dbc00a82e7002e006c01f8006803714a40ad8712800f0dc44ec836f146a16bc11185bf0562001a00bc6810792005a00ac371007227641b78a350b5e088c2df82b1000a14145258567002605d41b0802b002a291405b861f04c61e343af87e1031e0d9409d8a4119da0324610401586e200e44ec836f146a16bc1118013005602f400281570b7e0ac436f85770ada005429e803f11b602c42bf8c20802b0dc401c89d906de28d42d78223002600ac2df82b1000a001e5278a410bca0cd43008cfc800b004c1b8836f007228d40ba89d9006a0d841ec88111206001c78183b902f6291400d8a4b002a0014520401b8dbe0dc401a803b0d8215ac35e8da5004d001e1b8881107b2004c00383c701c6014a003c371007216fc2d7801307b22044481836f0056276451a8223000e006c52583390ad61b04158803500760bec1778bf7179e14645ef8db51cdd006e01c8371120627641b78a350b5e088c2df82b1027a151a009c37106de00e451a80350076294436e805d14460e3402280230a0a292c2b3801313060b9c014805b1492016400d8a40805300e41b88a4f06de28d451186dd13b216bc0148ec08027) (q (ReplayFast.packedGroup 6 0x2c401186bf01be028c29889fd007213fc3f88d650f4e2104012890302a2002c560800f062a07742f186890cfe0b6c1f58e3c804b000436f883d000e0cd42d2807913be0af415b8e9a804300040358943030a291400382270026260c1ec82e70656288c0a9801d004227f41ca84a306d6292200cc00100320f64195800100320f6400982e7010e14f44a18007130629140358185044e1b7c022856b1446054c00e802113fa0e542518a49081e1344250844100920152010c00101260e6c02f804701a50076000806b015e08a200cc0011286001c522889100d6062c0c282270dbe01142b580df09d2158c04c861d013e004c41e83ed02b202c401c801d004a006200ec00114461b1c481881102a2362452484b7089a05ac23583411b3a1f6200cc001044e01ac1148001012e02ba00bc001149d004e00986df004600040038071149e29042f28535148a03045258239002e187404c86ad08ee1fdc6b287d51082109c28686da802f00040388a4b148a250c003806b002e02dc1144017800229045228189017d004e0008226801f2ecc029400987b2000600980091d2200041d183a1003a003c07f801700f6121c2c5833108fa00ac01683fd037201942a840179d220064000400980023a441d18017001e08a4054801101120d4c1aa863d00ba002200cc6e50452002431680190ada121c79c801100ce115a007c00f1d220e8c000400f800202ac6d6802117ba01a40078062804302ac0108013011100860108ae7014a0322055c0ab0012004c00c40ab802601ea00ec3a700010016002801c80230014008404d800a0132046c005011902560028094814b00146e6403b800a00ea04fc00506b10276002849e810700142874081800a2f6203ec005173501e60028b9880db00145a34067800a3bca032c0051d25017e0028bc2808f00147194045800a1bf2018c00506bd00be14a8b7c8003004c0028229008a00c40008941045201f47918333005d01160008069008a25ec02f404580122df400c4001800a00041988047045201f40348031837201b2000c3311e46011c0008083000a25ec034806480030014000822906ce0cc40238dc512f6277c748866b173200c449e8223008a24742f38066808b001411489c7018a1482018c005000208a41b3807d076224ca017c229005e036200cc005013a006401a80450451006600280310ada00d45b9847f1d220ecc1148333003203441988b98806300140188034808b001403e804500f23c540d28333050100d6002807b013e15b411386df0dfa1aec0528bad006a0202052c0050452027c05280d1000d02a600280ba814b001405d847f04b9027e002809d8c66097201cc1a90072288c2d783890161026600286fa812f0fb41734093800a0ef40e58098812318f4098408f95ce0052044c0050bbd01ee002825c80e30014038407782aa1a72034c6330011017605e813080b3033c388405784ae093c65f404f821a099425c804f14ce1c74534405184ca13044438a590e3a296a008c01101ea095412d8afa809b1854306825c809700e445a403d8a86292a019c3630451004600880f4803b305c60c823d18350046553824f153d003e1d2875480130cc401e8611001218dc0028eab001e184416f85b1000e08a41f38011182201dc17680010d16030a004c03d0c2213c40dc862f001a02a405680ab013e005c19980090de21bd42b0851f03360142004c333007a1844278800d0c5e027c00b8005066200740dc800f04520f9c008816500960024759814f0065012e275856b00ba029201ec005001e00c2009c331008d003e11480c90686001400f8013007a0ff436c812b022e08bc02c809d001e025c048805703e2001c063804b0562013406e85cb0cf6090c289405984520324009812b022e0ff4199800500d2016404488f300020064068867b0d1a2fcc06640698452013406e4059802600f406583330662024a009c117066200144b9872b045203240478127045e0134002834303ce016400986f10dea09dc03d4013800a013439580c9011e049c1178333068601ec21482f300c2004c034407b84523254199807b01aa052405a40d583de154447c408f845e13cc00283e7009a08a40648333000a023c24e80d1105a01ec48640d181ba1a2464a407b81ae0354068816700f62ef206bc0d701b6059c0c640db83fe08ec5e640d798da059c5df40d5849e090c73740d198d608f463440cd8a26090c65440b5816a0fa2063c87f1c1103165be8064818739c460540bf95be360c1b240b3839202fa04dc1c90165023604d808d0dfd00ce4398033035502fe30c8bed017e2002059c5cf0165030625f8a40817f022c1cd40bd88f620d205cc3bb1bee2042020c44d08ca187402040b1946a00e44a040af9aa63b744a140958a1e0ca424f408386660062018c331008e02ea003c007066616fa003c90d0b7e254c0418a3b012a06944ca83a502fa001c72787a8800f16fc6d68a731456283c1148007066200c44e240078b7e254c0d289950662001a04ac3270b7d020e4a985bf005e08a202cc0bd00b208f411d8b0480b32d7c1218afa802300441148005008e02bc4fc8ead0c220b7c48e80b1005500461148005008e02bc4fc8ead0c22004404183e6802300141148047015e0044035825b04aa27e47568611012a154402c80b902de) (ReplayFast.packedGroup 4 0x3604180990966005c0428031000e007437280270d761a7c23186a300fe026c006804c802f007400b8071000e215c02c80230102011c016802b0d8e054c00f800700c2149c01880a70d3e026426984db0d5a0154017405987da002a02ac4df0041012e03682570095014e5738090809701b41278cbc80932f1c005403b8096012200fcceb004e0ba424c801f00750006000808e809f0004027405180020142024c00111b500f6000803c808f0004037404580020a22021c001021900fe00083fa807300041ed403580020af2019c00104710056000801480630004448402f80022922016c001130500ae0008a228053000404283fb150600fc51a401780e2005a012c17d076e376a011c001004600944a1806b06ce08a2012c03300d5008e00083ed016100860008074803300044084013811201cc09a8ed900ed004600080b8801f000419c400d85ee00c2005c00105cd001e0008007001600d4113856d0dbe139a005c001044e001c36f85c9014a18b4005808b108636c42b68229016601640148ae70022000400382270dbe029431685c90016022c02c8235001a210c6d8802f07da010c0eb400b800207140e48034800f01c40008a4f0002250c5228569111e001c44880190d5a089c36f8013083201ac0c4818b004220f451183ed0d8e))) (q (ReplayFast.packedGroup 3 0x24677802100fa00cc04a8c471a560054550800100ad003600b803f00d6062c0c480850062001c00e80810076002c00c80c9002205f450081390072006c15781471809001600b803f00d6062c0428007003a02040218229003e004c005805100320124064801102fa28040068663006a18f44b580048027007c00b8229096600fc035818b0312001c014803d003a020424280850062010c372805b01420024677802100fa00cc56f87f70fbe008c041804b00262a8400a40238142009c372861d00a611b400a844b0a9e027432886bb0119007e00b8085000e007404080430dca013c022800f99de375c0048025001d) (q (ReplayFast.packedGroup 2 0x1c014803d010a00740408043000200bc002803b0016006402480c9000600440ab8021007214f419a82af006e00d460c4005802e0214000802f000a01ac01f8189000e00a401e801d0102010c3728041001e0082000c017000a00fc035818b000e00a401e80850062007404080430dca003402d84d30142) (ReplayFast.packedGroup 0 0x452005c01f806b0316))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22430 : (runProg 6 (evenMask 217) (s22430,get4 s22430 0) p22430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6303 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h86 h88 h90 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22430 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1001,(R Z5548 u124 124),Z1001,Z1001⟩,⟨Z1779,Z6903,Z1779,Z1779⟩,(R Z2679 u124 124)⟩,⟨⟨Z180,(R (R Z4404 u48 48) u112 112),Z180,Z180⟩,⟨Z1163,Z5974,Z1163,Z1163⟩,⟨Z1988,Z7261,Z1988,Z1988⟩,Z2852⟩,⟨⟨(R u16 Z355 16),(R (R Z5007 u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z6306,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨Z2201,(R Z7575 u88 88),Z2201,Z2201⟩,(R u126 Z3209 126)⟩,⟨⟨(R u109 Z664 109),Z5267,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,Z6580,Z1579,Z1579⟩,(R u113 Z2506 113),Z3515⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5666,Z1042,Z1042⟩,⟨Z1852,(R Z6959 u88 88),Z1852,Z1852⟩,(R Z2755 u62 62)⟩,⟨⟨(R u65 Z221 65),(R (R Z4696 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z6044,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2018,(R Z7427 u88 88),Z2018,Z2018⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z372,(R (R Z5088 u78 78) u86 86),Z372,Z372⟩,⟨Z1403,Z6344,Z1403,Z1403⟩,⟨(R u107 Z2235 107),(R Z7657 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u64 Z3282 64)⟩,⟨⟨(R Z775 u80 80),Z5333,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1599,Z6642,Z1599,Z1599⟩,(R u49 Z2524 49),Z3559⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1099,(R (R Z5756 u48 48) u112 112),Z1099,Z1099⟩,⟨Z1885,Z7005,Z1885,Z1885⟩,Z2807⟩,⟨⟨Z286,(R (R Z4779 u48 48) u112 112),Z286,Z286⟩,⟨Z1213,(R Z6124 u88 88),Z1213,Z1213⟩,⟨Z2062,(R Z7489 u88 88),Z2062,Z2062⟩,(R u126 (R u90 Z2991 90) 126)⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5143 u48 48) u78 78) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1473,(R Z6401 u88 88),Z1473,Z1473⟩,⟨(R u45 Z2303 45),Z7779,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3376⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5404,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1615,Z6788,Z1615,Z1615⟩,(R u113 Z2557 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4170 u48 48) u78 78) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,(R (R (R Z5829 u48 48) u112 112) u124 124),Z1115,Z1115⟩,⟨Z1956,Z7141,Z1956,Z1956⟩,Z2833⟩,⟨⟨Z333,(R (R Z4871 u48 48) u112 112),Z333,Z333⟩,⟨(R Z1279 u26 26),Z6190,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2099 u112 112),Z7534,(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u107 Z557 107),(R (R Z5203 u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1519,(R Z6460 u88 88),Z1519,Z1519⟩,(R u109 Z2328 109),Z3463⟩,⟨⟨Z959,(R Z5487 u86 86),Z959,Z959⟩,⟨(R u64 (R u16 Z1641 16) 64),Z6849,(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,Z2628,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1014 u28 28),(R Z5563 u124 124),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1784,Z6933,Z1784,Z1784⟩,(R u49 Z2693 49)⟩,⟨⟨Z186,(R (R Z4496 u48 48) u112 112),Z186,Z186⟩,⟨Z1168,Z5986,Z1168,Z1168⟩,⟨Z1992,Z7402,Z1992,Z1992⟩,(R u64 Z2857 64)⟩,⟨⟨Z359,(R (R Z5037 u48 48) u112 112),Z359,Z359⟩,⟨Z1360,Z6318,Z1360,Z1360⟩,⟨Z2206,Z7599,Z2206,Z2206⟩,(R u64 Z3220 64)⟩,⟨⟨(R u16 Z683 16),(R (R Z5280 u48 48) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1583,Z6586,Z1583,Z1583⟩,(R u113 Z2510 113),Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,(R (R Z5682 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1859,Z6966,Z1859,Z1859⟩,(R u126 Z2762 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z4708 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R Z6056 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2043,(R Z7431 u88 88),Z2043,Z2043⟩,(R u113 Z2928 113)⟩,⟨⟨Z386,(R (R (R (R Z5097 u48 48) u78 78) u86 86) u112 112),Z386,Z386⟩,⟨(R u92 (R u90 Z1441 90) 92),Z6358,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u107 Z2240 107),(R Z7665 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3319⟩,⟨⟨(R u16 Z780 16),(R (R Z5358 u48 48) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1603,(R Z6719 u88 88),Z1603,Z1603⟩,(R u49 Z2529 49),Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z5769 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1889,Z7069,Z1889,Z1889⟩,Z2812⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4794 u48 48) u112 112),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1218,Z6138,Z1218,Z1218⟩,⟨Z2076,(R Z7501 u88 88),Z2076,Z2076⟩,(R u43 Z3018 43)⟩,⟨⟨Z500,(R (R (R Z5167 u48 48) u78 78) u112 112),Z500,Z500⟩,⟨Z1489,Z6406,Z1489,Z1489⟩,⟨(R u109 Z2314 109),Z7787,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3388⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5411 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1619,Z6801,Z1619,Z1619⟩,(R u49 Z2579 49),Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4236 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1150,(R (R Z5846 u48 48) u112 112),Z1150,Z1150⟩,⟨Z1966,Z7189,Z1966,Z1966⟩,Z2839⟩,⟨⟨Z340,(R (R (R Z4895 u48 48) u112 112) u124 124),Z340,Z340⟩,⟨(R u90 Z1287 90),Z6206,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7544,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z583 16),Z5223,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1533,(R Z6476 u88 88),Z1533,Z1533⟩,(R u45 Z2338 45),Z3488⟩,⟨⟨Z983,(R (R (R (R Z5500 u48 48) u86 86) u112 112) u124 124),Z983,Z983⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6853,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2648,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1023 92),(R (R (R Z5578 u48 48) u112 112) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u107 Z1819 107),Z6941,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2714 113)⟩,⟨⟨Z190,(R (R Z4570 u48 48) u112 112),Z190,Z190⟩,⟨Z1187,Z6002,Z1187,Z1187⟩,⟨Z1996,Z7416,Z1996,Z1996⟩,Z2867⟩,⟨⟨(R u16 Z364 16),(R (R Z5050 u48 48) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1374,Z6328,Z1374,Z1374⟩,⟨(R u107 Z2226 107),Z7603,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u16 Z729 16),(R (R Z5298 u48 48) u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1587,Z6592,Z1587,Z1587⟩,(R u113 Z2514 113),Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1089 u86 86),(R Z5706 u124 124),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1873,(R Z6974 u88 88),Z1873,Z1873⟩,Z2772⟩,⟨⟨Z261,(R Z4754 u78 78),Z261,Z261⟩,⟨Z1205,Z6088,Z1205,Z1205⟩,⟨Z2048,Z7455,Z2048,Z2048⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5105 u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1450 90) 92),Z6374,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u43 Z2245 43),(R Z7673 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3325⟩,⟨⟨(R u16 Z788 16),Z5375,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1607,Z6739,Z1607,Z1607⟩,(R u113 Z2549 113),Z3589⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1107,(R (R Z5782 u48 48) u112 112),Z1107,Z1107⟩,⟨(R u45 Z1904 45),Z7091,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2819⟩,⟨⟨Z308,Z4819,Z308,Z308⟩,⟨Z1223,Z6158,Z1223,Z1223⟩,⟨Z2082,(R Z7506 u88 88),Z2082,Z2082⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5178 u48 48) u78 78) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1503,Z6420,Z1503,Z1503⟩,(R u109 Z2320 109),Z3432⟩,⟨⟨(R Z907 u26 26),(R Z5443 u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1623,Z6812,Z1623,Z1623⟩,(R u113 Z2603 113),Z3653⟩⟩,⟨⟨⟨Z161,(R (R Z4296 u48 48) u112 112),Z161,Z161⟩,⟨Z1154,(R (R (R Z5863 u48 48) u112 112) u124 124),Z1154,Z1154⟩,⟨Z1972,(R Z7203 u88 88),Z1972,Z1972⟩,Z2843⟩,⟨⟨Z346,(R (R (R Z4916 u48 48) u78 78) u112 112),Z346,Z346⟩,⟨(R u92 (R u90 Z1335 90) 92),Z6294,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7561,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u92 Z611 92),(R Z5232 u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u126 (R u90 Z1558 90) 126),Z6498,(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,(R u45 (R u43 Z2394 43) 45),Z3495⟩,⟨⟨Z988,(R (R Z5527 u48 48) u112 112),Z988,Z988⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6869,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2660,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1030 92),Z5653,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1837,(R Z6947 u88 88),Z1837,Z1837⟩,(R u113 Z2726 113)⟩,⟨⟨Z194,(R (R Z4604 u48 48) u112 112),Z194,Z194⟩,⟨Z1191,Z6018,Z1191,Z1191⟩,⟨Z2008,Z7420,Z2008,Z2008⟩,(R Z2887 u128 128)⟩,⟨⟨(R u16 Z368 16),(R Z5074 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1388 92),Z6336,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2230 107),(R Z7653 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3263⟩,⟨⟨Z767,(R (R Z5306 u48 48) u112 112),Z767,Z767⟩,⟨Z1591,Z6616,Z1591,Z1591⟩,(R u113 Z2520 113),Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1094,Z5719,Z1094,Z1094⟩,⟨Z1880,(R Z6980 u88 88),Z1880,Z1880⟩,Z2787⟩,⟨⟨Z268,(R (R Z4765 u78 78) u124 124),Z268,Z268⟩,⟨Z1209,Z6114,Z1209,Z1209⟩,⟨Z2053,Z7459,Z2053,Z2053⟩,(R u126 Z2978 126)⟩,⟨⟨Z455,(R Z5127 u78 78),Z455,Z455⟩,⟨(R (R u92 Z1464 92) u124 124),Z6386,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u107 Z2270 107),Z7773,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3351⟩,⟨⟨(R (R u16 Z801 16) u48 48),(R (R Z5385 u48 48) u112 112),(R (R u16 Z801 16) u48 48),(R (R u16 Z801 16) u48 48)⟩,⟨Z1611,Z6779,Z1611,Z1611⟩,(R u113 Z2553 113),Z3602⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4032 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,(R (R (R Z5808 u48 48) u112 112) u124 124),Z1111,Z1111⟩,⟨(R u109 Z1931 109),(R Z7113 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2823⟩,⟨⟨Z323,(R (R Z4854 u48 48) u112 112),Z323,Z323⟩,⟨Z1227,Z6178,Z1227,Z1227⟩,⟨Z2091,Z7513,Z2091,Z2091⟩,(R u64 Z3069 64)⟩,⟨⟨(R u107 Z547 107),Z5194,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1514,Z6440,Z1514,Z1514⟩,(R u109 Z2324 109),Z3451⟩,⟨⟨Z936,(R (R (R Z5468 u48 48) u86 86) u112 112),Z936,Z936⟩,⟨(R u16 Z1633 16),(R Z6823 u88 88),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2614 113),Z3671⟩⟩,⟨⟨⟨Z173,(R Z4355 u86 86),Z173,Z173⟩,⟨Z1158,Z5958,Z1158,Z1158⟩,⟨Z1982,Z7218,Z1982,Z1982⟩,Z2847⟩,⟨⟨Z350,(R (R Z4947 u48 48) u112 112),Z350,Z350⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z6301 u88 88),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨Z2175,(R Z7571 u88 88),Z2175,Z2175⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R u109 Z657 109),(R (R Z5253 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,Z6526,Z1575,Z1575⟩,(R u109 (R u107 Z2421 107) 109),Z3501⟩,⟨⟨Z993,(R Z5539 u124 124),Z993,Z993⟩,⟨Z1755,Z6887,Z1755,Z1755⟩,Z2673,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1002,Z5550,Z1002,Z1002⟩,⟨Z1780,Z6904,Z1780,Z1780⟩,(R Z2680 u124 124)⟩,⟨⟨Z182,Z4406,Z182,Z182⟩,⟨Z1164,Z5976,Z1164,Z1164⟩,⟨Z1989,Z7269,Z1989,Z1989⟩,Z2853⟩,⟨⟨Z356,(R (R Z5016 u48 48) u112 112),Z356,Z356⟩,⟨(R u92 (R u90 Z1349 90) 92),Z6313,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨Z2202,(R Z7576 u88 88),Z2202,Z2202⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R Z665 u78 78),(R (R Z5272 u48 48) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1580,Z6582,Z1580,Z1580⟩,(R u113 Z2507 113),Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R (R Z5667 u48 48) u112 112),Z1044,Z1044⟩,⟨Z1853,Z6960,Z1853,Z1853⟩,(R Z2756 u62 62)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4698 u48 48) u112 112) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1196 u88 88),Z6050,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2020,(R Z7428 u88 88),Z2020,Z2020⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u16 Z373 16),(R (R Z5090 u78 78) u86 86),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1404,Z6350,Z1404,Z1404⟩,⟨(R u107 Z2237 107),(R Z7658 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u64 (R (R Z3290 u48 48) u62 62) 64)⟩,⟨⟨Z776,(R (R Z5335 u48 48) u112 112),Z776,Z776⟩,⟨Z1600,Z6682,Z1600,Z1600⟩,(R u49 Z2525 49),Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1100,Z5757,Z1100,Z1100⟩,⟨Z1886,Z7006,Z1886,Z1886⟩,Z2809⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4785,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1214,Z6126,Z1214,Z1214⟩,⟨Z2068,Z7492,Z2068,Z2068⟩,Z2999⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5152 u48 48) u78 78) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1477,(R Z6402 u88 88),Z1477,Z1477⟩,⟨(R u45 Z2306 45),Z7782,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5405 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1616,(R Z6794 u88 88),Z1616,Z1616⟩,(R u113 Z2558 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1119,(R (R Z5831 u48 48) u112 112),Z1119,Z1119⟩,⟨Z1962,Z7142,Z1962,Z1962⟩,Z2834⟩,⟨⟨Z334,(R (R Z4878 u48 48) u112 112),Z334,Z334⟩,⟨(R u90 Z1281 90),Z6198,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2100 u112 112),Z7535,(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z565,Z5207,Z565,Z565⟩,⟨Z1521,(R Z6464 u88 88),Z1521,Z1521⟩,Z2329,Z3464⟩,⟨⟨Z969,(R (R (R Z5489 u48 48) u86 86) u112 112),Z969,Z969⟩,⟨(R u64 (R u16 Z1645 16) 64),Z6850,(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,Z2639,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1017 92),(R (R Z5567 u48 48) u112 112),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u43 Z1789 43),(R Z6934 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2694 49)⟩,⟨⟨Z187,(R Z4504 u124 124),Z187,Z187⟩,⟨Z1172,Z5994,Z1172,Z1172⟩,⟨Z1993,Z7406,Z1993,Z1993⟩,(R u64 Z2858 64)⟩,⟨⟨Z360,(R (R Z5042 u48 48) u112 112),Z360,Z360⟩,⟨Z1371,Z6320,Z1371,Z1371⟩,⟨(R u43 Z2216 43),Z7600,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3237⟩,⟨⟨(R u16 Z685 16),(R (R Z5287 u48 48) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1584,Z6587,Z1584,Z1584⟩,(R u113 Z2511 113),Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5698 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1862,Z6967,Z1862,Z1862⟩,Z2763⟩,⟨⟨(R u65 Z237 65),(R Z4728 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1202,Z6066,Z1202,Z1202⟩,⟨Z2044,(R Z7432 u88 88),Z2044,Z2044⟩,Z2942⟩,⟨⟨Z392,(R (R Z5101 u78 78) u86 86),Z392,Z392⟩,⟨(R u92 (R u90 Z1442 90) 92),Z6366,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u107 Z2241 107),(R Z7667 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3320⟩,⟨⟨(R u16 Z782 16),Z5362,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1604,Z6722,Z1604,Z1604⟩,(R u49 Z2530 49),Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R (R Z5774 u48 48) u112 112),Z1104,Z1104⟩,⟨Z1890,(R Z7070 u88 88),Z1890,Z1890⟩,Z2815⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4795,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1219,Z6142,Z1219,Z1219⟩,⟨Z2078,(R Z7503 u88 88),Z2078,Z2078⟩,(R u107 Z3037 107)⟩,⟨⟨(R u90 Z501 90),(R Z5168 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1490,Z6414,Z1490,Z1490⟩,⟨(R u109 Z2315 109),Z7788,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3415⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5412 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1620,(R Z6806 u88 88),Z1620,Z1620⟩,(R u49 Z2587 49),Z3639⟩⟩,⟨⟨⟨Z139,(R Z4244 u124 124),Z139,Z139⟩,⟨Z1151,(R (R Z5853 u48 48) u112 112),Z1151,Z1151⟩,⟨Z1967,(R Z7190 u88 88),Z1967,Z1967⟩,Z2840⟩,⟨⟨Z341,(R (R Z4897 u48 48) u112 112),Z341,Z341⟩,⟨Z1293,Z6214,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7546,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z589 u28 28),Z5224,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1540 u26 26),(R Z6480 u88 88),(R Z1540 u26 26),(R Z1540 u26 26)⟩,(R u126 (R u109 Z2361 109) 126),Z3489⟩,⟨⟨Z984,(R (R (R Z5502 u48 48) u86 86) u112 112),Z984,Z984⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6857,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2650,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3771,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1024 92),(R (R Z5580 u48 48) u112 112),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u107 Z1827 107),Z6942,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2718 113)⟩,⟨⟨Z191,(R (R Z4572 u48 48) u112 112),Z191,Z191⟩,⟨Z1188,Z6010,Z1188,Z1188⟩,⟨Z2000,Z7417,Z2000,Z2000⟩,Z2869⟩,⟨⟨Z365,(R (R Z5058 u78 78) u86 86),Z365,Z365⟩,⟨Z1378,Z6330,Z1378,Z1378⟩,⟨(R u107 Z2227 107),(R Z7635 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u16 Z732 16),Z5302,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1588,Z6594,Z1588,Z1588⟩,(R u113 Z2515 113),Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1090 u86 86),Z5711,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1875,(R Z6975 u88 88),Z1875,Z1875⟩,(R u126 Z2774 126)⟩,⟨⟨Z262,(R Z4758 u78 78),Z262,Z262⟩,⟨Z1206,Z6102,Z1206,Z1206⟩,⟨Z2049,Z7456,Z2049,Z2049⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z5110 u48 48) u78 78) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1451 90) 92),Z6378,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u43 Z2246 43),Z7698,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3326⟩,⟨⟨(R u16 Z789 16),(R (R Z5377 u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1608,Z6742,Z1608,Z1608⟩,(R u113 Z2550 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R Z5783 u124 124),Z1108,Z1108⟩,⟨(R u109 Z1918 109),(R Z7095 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2820⟩,⟨⟨Z309,(R (R Z4821 u48 48) u112 112),Z309,Z309⟩,⟨Z1224,Z6162,Z1224,Z1224⟩,⟨Z2085,(R Z7507 u88 88),Z2085,Z2085⟩,(R u64 Z3053 64)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5183 u48 48) u78 78) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1506,Z6422,Z1506,Z1506⟩,(R u109 Z2321 109),Z3433⟩,⟨⟨(R Z908 u26 26),(R (R (R Z5449 u48 48) u86 86) u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1624,Z6815,Z1624,Z1624⟩,(R u113 Z2604 113),Z3654⟩⟩,⟨⟨⟨Z162,(R Z4304 u124 124),Z162,Z162⟩,⟨Z1155,(R (R Z5865 u48 48) u112 112),Z1155,Z1155⟩,⟨Z1973,Z7206,Z1973,Z1973⟩,Z2844⟩,⟨⟨Z347,Z4926,Z347,Z347⟩,⟨(R u92 (R u90 Z1336 90) 92),Z6296,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨Z2155,(R Z7567 u88 88),Z2155,Z2155⟩,(R u126 Z3193 126)⟩,⟨⟨(R Z613 u80 80),Z5234,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1572,Z6504,Z1572,Z1572⟩,(R u45 (R u43 Z2395 43) 45),Z3496⟩,⟨⟨Z989,(R Z5529 u124 124),Z989,Z989⟩,⟨Z1731,Z6870,Z1731,Z1731⟩,Z2661,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,(R (R Z5658 u48 48) u112 112),Z1031,Z1031⟩,⟨Z1841,Z6950,Z1841,Z1841⟩,Z2731⟩,⟨⟨(R u1 Z195 1),(R (R Z4632 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,Z6022,Z1192,Z1192⟩,⟨Z2012,(R Z7423 u88 88),Z2012,Z2012⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z369,(R Z5078 u78 78),Z369,Z369⟩,⟨(R u92 Z1391 92),Z6338,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2232 107),(R Z7654 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3269 64)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5322 u48 48) u86 86) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1592,Z6624,Z1592,Z1592⟩,(R u113 Z2521 113),Z3553⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R (R Z5743 u48 48) u112 112),Z1096,Z1096⟩,⟨Z1882,Z7002,Z1882,Z1882⟩,Z2795⟩,⟨⟨Z270,(R Z4767 u78 78),Z270,Z270⟩,⟨Z1210,Z6116,Z1210,Z1210⟩,⟨Z2055,Z7464,Z2055,Z2055⟩,(R u126 (R u90 Z2979 90) 126)⟩,⟨⟨Z459,(R Z5128 u78 78),Z459,Z459⟩,⟨Z1466,Z6390,Z1466,Z1466⟩,⟨(R u107 Z2272 107),Z7776,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3357⟩,⟨⟨(R (R u16 Z803 16) u48 48),(R (R Z5392 u48 48) u112 112),(R (R u16 Z803 16) u48 48),(R (R u16 Z803 16) u48 48)⟩,⟨Z1612,Z6780,Z1612,Z1612⟩,(R u113 Z2554 113),Z3603⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4102 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,(R (R Z5810 u48 48) u112 112),Z1112,Z1112⟩,⟨Z1939,Z7138,Z1939,Z1939⟩,Z2828⟩,⟨⟨Z328,(R (R Z4863 u48 48) u112 112),Z328,Z328⟩,⟨Z1267,Z6180,Z1267,Z1267⟩,⟨Z2094,Z7531,Z2094,Z2094⟩,(R Z3076 u28 28)⟩,⟨⟨(R u107 Z548 107),Z5196,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1515,Z6442,Z1515,Z1515⟩,(R u109 Z2325 109),Z3452⟩,⟨⟨Z941,(R (R (R Z5476 u48 48) u86 86) u112 112),Z941,Z941⟩,⟨(R u64 Z1634 64),(R Z6824 u88 88),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u113 Z2616 113),Z3672⟩⟩,⟨⟨⟨Z174,(R (R Z4401 u48 48) u112 112),Z174,Z174⟩,⟨Z1159,Z5962,Z1159,Z1159⟩,⟨Z1983,(R Z7229 u88 88),Z1983,Z1983⟩,(R u64 Z2848 64)⟩,⟨⟨Z351,(R (R (R Z4961 u48 48) u86 86) u112 112),Z351,Z351⟩,⟨(R u92 (R u90 Z1345 90) 92),(R Z6302 u88 88),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨Z2176,(R Z7572 u88 88),Z2176,Z2176⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R u109 Z659 109),Z5257,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1576,Z6570,Z1576,Z1576⟩,(R u49 Z2495 49),Z3503⟩,⟨⟨Z995,Z5541,Z995,Z995⟩,⟨Z1756,Z6892,Z1756,Z1756⟩,(R Z2675 u124 124),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1005,(R (R Z5554 u48 48) u112 112),Z1005,Z1005⟩,⟨Z1781,(R Z6905 u88 88),Z1781,Z1781⟩,Z2681⟩,⟨⟨Z184,(R Z4412 u124 124),Z184,Z184⟩,⟨Z1166,Z5978,Z1166,Z1166⟩,⟨Z1990,Z7398,Z1990,Z1990⟩,(R u64 Z2854 64)⟩,⟨⟨Z357,(R (R Z5024 u48 48) u112 112),Z357,Z357⟩,⟨(R u90 Z1353 90),Z6314,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2204,Z7597,Z2204,Z2204⟩,Z3211⟩,⟨⟨(R u16 Z674 16),Z5276,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1581,Z6584,Z1581,Z1581⟩,(R u113 Z2508 113),Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,Z5671,Z1063,Z1063⟩,⟨Z1856,Z6962,Z1856,Z1856⟩,Z2757⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4700 u48 48) u112 112) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),Z6052,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2028,(R Z7429 u88 88),Z2028,Z2028⟩,(R u49 Z2902 49)⟩,⟨⟨Z380,(R (R Z5094 u78 78) u86 86),Z380,Z380⟩,⟨Z1412,Z6352,Z1412,Z1412⟩,⟨(R u107 Z2238 107),(R Z7660 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3317⟩,⟨⟨(R u16 Z778 16),Z5339,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1601,Z6694,Z1601,Z1601⟩,(R u49 Z2526 49),Z3561⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,(R (R Z5763 u48 48) u112 112),Z1101,Z1101⟩,⟨Z1887,Z7007,Z1887,Z1887⟩,Z2810⟩,⟨⟨(R Z295 u78 78),Z4789,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1215,Z6134,Z1215,Z1215⟩,⟨Z2072,Z7493,Z2072,Z2072⟩,(R u43 Z3005 43)⟩,⟨⟨(R u90 Z488 90),(R Z5153 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1478,(R Z6403 u88 88),Z1478,Z1478⟩,⟨(R u45 Z2312 45),Z7783,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5408 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1617,Z6797,Z1617,Z1617⟩,Z2575,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4216,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R (R Z5843 u48 48) u112 112),Z1148,Z1148⟩,⟨Z1964,Z7167,Z1964,Z1964⟩,Z2835⟩,⟨⟨Z335,(R (R Z4889 u48 48) u112 112),Z335,Z335⟩,⟨(R u90 Z1284 90),Z6202,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2101 u112 112),Z7536,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u16 Z570 16),(R Z5214 u86 86),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1522,(R Z6470 u88 88),Z1522,Z1522⟩,(R u45 Z2334 45),Z3472⟩,⟨⟨Z980,(R (R (R Z5494 u48 48) u86 86) u112 112),Z980,Z980⟩,⟨(R u92 Z1652 92),Z6851,(R u92 Z1652 92),(R u92 Z1652 92)⟩,Z2645,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R (R Z5572 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1807,Z6937,Z1807,Z1807⟩,(R u113 Z2708 113)⟩,⟨⟨Z188,(R (R Z4536 u48 48) u112 112),Z188,Z188⟩,⟨Z1185,Z5998,Z1185,Z1185⟩,⟨Z1994,(R Z7411 u88 88),Z1994,Z1994⟩,(R u64 Z2860 64)⟩,⟨⟨(R u16 Z361 16),(R (R Z5047 u48 48) u112 112),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1372,Z6322,Z1372,Z1372⟩,⟨(R u43 Z2222 43),Z7601,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3252⟩,⟨⟨Z688,(R (R Z5293 u48 48) u112 112),Z688,Z688⟩,⟨Z1585,Z6588,Z1585,Z1585⟩,(R u113 Z2512 113),Z3533⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1083,(R (R (R Z5699 u48 48) u112 112) u124 124),Z1083,Z1083⟩,⟨Z1863,Z6969,Z1863,Z1863⟩,(R u126 Z2768 126)⟩,⟨⟨(R u65 Z239 65),(R (R Z4746 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1203,Z6068,Z1203,Z1203⟩,⟨Z2046,Z7453,Z2046,Z2046⟩,Z2946⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5103 u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u92 Z1444 92),Z6368,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2242,(R Z7668 u88 88),Z2242,Z2242⟩,Z3322⟩,⟨⟨(R u16 Z783 16),(R (R Z5368 u48 48) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1605,Z6725,Z1605,Z1605⟩,(R u49 Z2531 49),Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5779 u48 48) u112 112),Z1105,Z1105⟩,⟨(R u45 Z1892 45),Z7073,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2817⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R Z4808 u48 48) u86 86) u112 112),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1221,Z6150,Z1221,Z1221⟩,⟨Z2079,(R Z7504 u88 88),Z2079,Z2079⟩,(R u107 Z3041 107)⟩,⟨⟨(R u90 Z505 90),(R (R (R Z5173 u48 48) u78 78) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1494,Z6416,Z1494,Z1494⟩,⟨(R u109 Z2316 109),Z7791,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3417⟩,⟨⟨(R Z904 u26 26),(R Z5420 u86 86),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1621,Z6809,Z1621,Z1621⟩,(R u49 Z2588 49),Z3649⟩⟩,⟨⟨⟨Z141,Z4258,Z141,Z141⟩,⟨Z1152,(R (R (R Z5854 u48 48) u112 112) u124 124),Z1152,Z1152⟩,⟨Z1968,Z7193,Z1968,Z1968⟩,Z2841⟩,⟨⟨Z343,(R Z4898 u124 124),Z343,Z343⟩,⟨Z1306,Z6216,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7552,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u92 Z599 92),Z5225,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u126 Z1549 126),(R Z6484 u88 88),(R u126 Z1549 126),(R u126 Z1549 126)⟩,(R u126 (R u109 Z2363 109) 126),Z3491⟩,⟨⟨Z985,Z5521,Z985,Z985⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6860,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2651,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R Z5581 u124 124),Z1025,Z1025⟩,⟨(R u107 Z1828 107),Z6944,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2720 113)⟩,⟨⟨Z192,Z4576,Z192,Z192⟩,⟨Z1189,Z6012,Z1189,Z1189⟩,⟨Z2003,Z7418,Z2003,Z2003⟩,Z2872⟩,⟨⟨Z366,(R Z5063 u78 78),Z366,Z366⟩,⟨(R Z1383 u28 28),Z6332,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2228 107),(R Z7636 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3261 u128 128)⟩,⟨⟨Z750,(R (R Z5303 u48 48) u112 112),Z750,Z750⟩,⟨Z1589,Z6610,Z1589,Z1589⟩,(R u113 Z2516 113),Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1091 u86 86),(R (R Z5712 u48 48) u112 112),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1876,(R Z6977 u88 88),Z1876,Z1876⟩,(R u126 Z2777 126)⟩,⟨⟨Z263,(R (R (R Z4763 u48 48) u78 78) u112 112),Z263,Z263⟩,⟨Z1207,Z6110,Z1207,Z1207⟩,⟨Z2050,Z7457,Z2050,Z2050⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5111 u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1453 90) 92),Z6382,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u43 Z2250 43),Z7769,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3328⟩,⟨⟨(R u16 Z791 16),Z5378,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1609,Z6743,Z1609,Z1609⟩,(R u113 Z2551 113),Z3595⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3890,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1109,(R (R Z5797 u48 48) u112 112),Z1109,Z1109⟩,⟨(R u109 Z1924 109),Z7098,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2821⟩,⟨⟨Z320,(R Z4823 u124 124),Z320,Z320⟩,⟨Z1225,Z6174,Z1225,Z1225⟩,⟨Z2087,(R Z7509 u88 88),Z2087,Z2087⟩,(R u64 Z3057 64)⟩,⟨⟨(R u107 Z542 107),(R (R (R (R Z5184 u48 48) u78 78) u112 112) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1507,Z6430,Z1507,Z1507⟩,(R u109 Z2322 109),Z3434⟩,⟨⟨(R u90 Z923 90),(R Z5456 u86 86),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1625,(R Z6820 u88 88),Z1625,Z1625⟩,(R u113 Z2605 113),Z3656⟩⟩,⟨⟨⟨Z164,(R (R (R Z4350 u48 48) u86 86) u112 112),Z164,Z164⟩,⟨Z1156,(R (R (R Z5867 u48 48) u112 112) u124 124),Z1156,Z1156⟩,⟨Z1979,Z7209,Z1979,Z1979⟩,(R u64 Z2845 64)⟩,⟨⟨Z348,(R (R Z4932 u48 48) u112 112),Z348,Z348⟩,⟨(R u92 (R u90 Z1337 90) 92),Z6298,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨Z2171,(R Z7569 u88 88),Z2171,Z2171⟩,(R u126 Z3201 126)⟩,⟨⟨(R u45 Z628 45),Z5247,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1573,Z6514,Z1573,Z1573⟩,(R u109 (R u107 Z2419 107) 109),Z3498⟩,⟨⟨Z990,Z5532,Z990,Z990⟩,⟨Z1742,Z6871,Z1742,Z1742⟩,Z2666,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3797,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1035 92),(R Z5660 u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1849,Z6954,Z1849,Z1849⟩,Z2734⟩,⟨⟨(R u1 Z200 1),(R (R Z4656 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1193,Z6032,Z1193,Z1193⟩,⟨Z2015,(R Z7425 u88 88),Z2015,Z2015⟩,(R Z2889 u88 88)⟩,⟨⟨(R u16 Z370 16),(R (R (R Z5083 u48 48) u78 78) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1394 92),Z6340,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2233 107),(R Z7655 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z773 u80 80),Z5328,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1594,Z6634,Z1594,Z1594⟩,Z2522,Z3555⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3849,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1097,(R (R (R Z5744 u48 48) u112 112) u124 124),Z1097,Z1097⟩,⟨Z1883,Z7003,Z1883,Z1883⟩,Z2797⟩,⟨⟨Z273,Z4768,Z273,Z273⟩,⟨Z1211,Z6118,Z1211,Z1211⟩,⟨Z2056,Z7470,Z2056,Z2056⟩,(R u126 Z2989 126)⟩,⟨⟨Z472,(R (R (R Z5133 u48 48) u78 78) u112 112),Z472,Z472⟩,⟨Z1467,Z6394,Z1467,Z1467⟩,⟨(R u107 Z2277 107),Z7777,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5398 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1613,(R Z6781 u88 88),Z1613,Z1613⟩,(R u113 Z2555 113),Z3610⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4104 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1113,(R (R Z5823 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1943,Z7139,Z1943,Z1943⟩,Z2830⟩,⟨⟨Z329,Z4864,Z329,Z329⟩,⟨(R Z1275 u26 26),Z6182,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2096 u112 112),Z7532,(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z551 107),Z5198,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1516,(R Z6452 u88 88),Z1516,Z1516⟩,(R u109 Z2326 109),Z3454⟩,⟨⟨Z954,(R Z5482 u86 86),Z954,Z954⟩,⟨(R u64 (R u16 Z1635 16) 64),(R Z6826 u88 88),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,(R u113 Z2617 113),Z3674⟩⟩,⟨⟨⟨Z178,(R (R Z4402 u48 48) u112 112),Z178,Z178⟩,⟨Z1160,Z5970,Z1160,Z1160⟩,⟨Z1984,(R Z7230 u88 88),Z1984,Z1984⟩,(R u64 Z2849 64)⟩,⟨⟨Z352,(R (R Z4974 u48 48) u112 112),Z352,Z352⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z6303 u88 88),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨Z2177,(R Z7573 u88 88),Z2177,Z2177⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R u109 Z660 109),Z5258,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1577,Z6572,Z1577,Z1577⟩,(R u49 Z2499 49),Z3505⟩,⟨⟨Z996,(R (R Z5546 u48 48) u112 112),Z996,Z996⟩,⟨Z1774,Z6898,Z1774,Z1774⟩,(R Z2676 u124 124),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1008,(R (R Z5561 u48 48) u112 112),Z1008,Z1008⟩,⟨Z1782,Z6908,Z1782,Z1782⟩,(R u49 Z2682 49)⟩,⟨⟨Z185,Z4476,Z185,Z185⟩,⟨Z1167,(R Z5984 u88 88),Z1167,Z1167⟩,⟨Z1991,(R Z7399 u88 88),Z1991,Z1991⟩,(R u64 Z2855 64)⟩,⟨⟨(R u16 Z358 16),(R (R Z5031 u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u90 Z1358 90),Z6316,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2205,Z7598,Z2205,Z2205⟩,(R u64 Z3216 64)⟩,⟨⟨(R u16 Z682 16),Z5279,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1582,Z6585,Z1582,Z1582⟩,(R u113 Z2509 113),Z3521⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨Z1064,(R (R Z5675 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1858,Z6964,Z1858,Z1858⟩,(R Z2760 u62 62)⟩,⟨⟨(R u65 Z227 65),(R (R Z4706 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),(R Z6054 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2032,(R Z7430 u88 88),Z2032,Z2032⟩,(R u113 Z2921 113)⟩,⟨⟨Z383,(R (R Z5096 u78 78) u86 86),Z383,Z383⟩,⟨(R u92 (R u90 Z1440 90) 92),(R Z6356 u88 88),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u107 Z2239 107),(R Z7663 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3318⟩,⟨⟨(R u16 Z779 16),Z5356,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1602,Z6717,Z1602,Z1602⟩,(R u49 Z2528 49),Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,Z5764,Z1102,Z1102⟩,⟨Z1888,Z7016,Z1888,Z1888⟩,Z2811⟩,⟨⟨(R Z296 u86 86),Z4792,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1217,Z6136,Z1217,Z1217⟩,⟨(R Z2074 u48 48),Z7494,(R Z2074 u48 48),(R Z2074 u48 48)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u90 Z499 90),(R (R (R Z5160 u48 48) u78 78) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1479,(R Z6404 u88 88),Z1479,Z1479⟩,⟨(R u109 Z2313 109),Z7784,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5409 u48 48) u112 112) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1618,Z6800,Z1618,Z1618⟩,(R u49 Z2576 49),Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4234 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1149,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1149,Z1149⟩,⟨Z1965,Z7188,Z1965,Z1965⟩,Z2836⟩,⟨⟨Z336,(R (R Z4894 u48 48) u112 112),Z336,Z336⟩,⟨(R u90 Z1286 90),Z6204,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2102,Z7537,Z2102,Z2102⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5217 u48 48) u86 86) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1527,(R Z6472 u88 88),Z1527,Z1527⟩,(R u45 Z2336 45),Z3473⟩,⟨⟨Z981,(R (R (R Z5499 u48 48) u86 86) u112 112),Z981,Z981⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z6852,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,Z2646,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R (R Z5577 u48 48) u112 112),Z1019,Z1019⟩,⟨(R u107 Z1815 107),Z6939,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2713 113)⟩,⟨⟨Z189,(R (R Z4569 u48 48) u112 112),Z189,Z189⟩,⟨Z1186,Z6000,Z1186,Z1186⟩,⟨Z1995,Z7414,Z1995,Z1995⟩,Z2863⟩,⟨⟨Z363,(R (R (R Z5048 u48 48) u112 112) u124 124),Z363,Z363⟩,⟨Z1373,Z6326,Z1373,Z1373⟩,⟨(R u43 Z2225 43),Z7602,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3255⟩,⟨⟨Z696,Z5297,Z696,Z696⟩,⟨Z1586,Z6590,Z1586,Z1586⟩,(R u113 Z2513 113),Z3542⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1084,(R (R Z5701 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1869,(R Z6973 u88 88),Z1869,Z1869⟩,(R u126 Z2771 126)⟩,⟨⟨Z247,(R Z4752 u78 78),Z247,Z247⟩,⟨Z1204,Z6072,Z1204,Z1204⟩,⟨Z2047,Z7454,Z2047,Z2047⟩,Z2949⟩,⟨⟨(R Z402 u88 88),(R Z5104 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 Z1445 92),Z6370,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2244 43),(R Z7669 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3324⟩,⟨⟨(R u16 Z785 16),Z5374,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1606,Z6726,Z1606,Z1606⟩,(R u49 Z2532 49),Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R (R (R Z5780 u48 48) u112 112) u124 124),Z1106,Z1106⟩,⟨(R u45 Z1898 45),Z7086,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2818⟩,⟨⟨Z300,Z4816,Z300,Z300⟩,⟨Z1222,Z6156,Z1222,Z1222⟩,⟨Z2081,(R Z7505 u88 88),Z2081,Z2081⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z507 u78 78),(R Z5174 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1497,Z6418,Z1497,Z1497⟩,⟨(R u109 Z2317 109),Z7792,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3418⟩,⟨⟨Z906,(R (R (R Z5426 u48 48) u86 86) u112 112),Z906,Z906⟩,⟨Z1622,Z6810,Z1622,Z1622⟩,(R u113 Z2602 113),Z3652⟩⟩,⟨⟨⟨Z160,(R (R Z4294 u48 48) u112 112),Z160,Z160⟩,⟨Z1153,(R (R Z5856 u48 48) u112 112),Z1153,Z1153⟩,⟨Z1969,Z7202,Z1969,Z1969⟩,(R u64 Z2842 64)⟩,⟨⟨Z344,(R (R Z4906 u78 78) u86 86),Z344,Z344⟩,⟨(R u92 (R u90 Z1334 90) 92),Z6218,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7555,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u92 Z605 92),(R (R Z5230 u48 48) u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u126 (R u90 Z1552 90) 126),(R Z6488 u88 88),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,(R u45 (R u43 Z2393 43) 45),Z3493⟩,⟨⟨Z986,Z5522,Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6863,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2652,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1029 92),Z5583,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1833,Z6946,Z1833,Z1833⟩,(R u113 Z2725 113)⟩,⟨⟨Z193,Z4588,Z193,Z193⟩,⟨Z1190,Z6014,Z1190,Z1190⟩,⟨Z2006,Z7419,Z2006,Z2006⟩,Z2878⟩,⟨⟨(R u16 Z367 16),(R (R (R Z5068 u48 48) u78 78) u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1385 u28 28),Z6334,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2229 107),(R Z7652 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3262 u128 128)⟩,⟨⟨Z764,(R (R (R Z5304 u48 48) u112 112) u124 124),Z764,Z764⟩,⟨Z1590,Z6612,Z1590,Z1590⟩,(R u113 Z2518 113),Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1093 u86 86),Z5716,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1879,(R Z6978 u88 88),Z1879,Z1879⟩,(R Z2783 u86 86)⟩,⟨⟨Z267,(R Z4764 u78 78),Z267,Z267⟩,⟨Z1208,Z6112,Z1208,Z1208⟩,⟨Z2052,Z7458,Z2052,Z2052⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u1 Z414 1),(R (R Z5112 u78 78) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1456 92),Z6384,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2252 43),Z7772,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3337⟩,⟨⟨(R u16 Z794 16),Z5381,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1610,Z6758,Z1610,Z1610⟩,(R u113 Z2552 113),Z3598⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3991 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1110,(R (R Z5807 u48 48) u112 112),Z1110,Z1110⟩,⟨(R u109 Z1925 109),(R Z7109 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2822⟩,⟨⟨Z321,(R (R Z4844 u48 48) u112 112),Z321,Z321⟩,⟨Z1226,Z6176,Z1226,Z1226⟩,⟨Z2088,(R Z7510 u88 88),Z2088,Z2088⟩,(R u64 Z3063 64)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5186 u48 48) u78 78) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1513,Z6434,Z1513,Z1513⟩,(R u109 Z2323 109),Z3437⟩,⟨⟨(R Z932 u86 86),(R (R (R Z5459 u48 48) u86 86) u112 112),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1627,(R Z6821 u88 88),Z1627,Z1627⟩,(R u113 Z2612 113),Z3660⟩⟩,⟨⟨⟨Z172,(R (R (R Z4352 u48 48) u86 86) u112 112),Z172,Z172⟩,⟨Z1157,Z5895,Z1157,Z1157⟩,⟨Z1981,(R Z7215 u88 88),Z1981,Z1981⟩,Z2846⟩,⟨⟨Z349,Z4936,Z349,Z349⟩,⟨(R u90 Z1342 90),Z6300,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2174,(R Z7570 u88 88),Z2174,Z2174⟩,(R u126 Z3202 126)⟩,⟨⟨(R u45 Z634 45),Z5248,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1574,Z6518,Z1574,Z1574⟩,(R u109 (R u107 Z2420 107) 109),Z3500⟩,⟨⟨Z992,(R (R Z5537 u48 48) u112 112),Z992,Z992⟩,⟨Z1754,Z6872,Z1754,Z1754⟩,Z2667,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),Z5662,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1850,Z6956,Z1850,Z1850⟩,Z2750⟩,⟨⟨(R u1 Z206 1),(R (R Z4676 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1194,Z6042,Z1194,Z1194⟩,⟨Z2017,(R Z7426 u88 88),Z2017,Z2017⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u16 Z371 16),(R Z5084 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1395 92),Z6342,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2234 107),(R Z7656 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 Z3273 64)⟩,⟨⟨(R Z774 u80 80),Z5330,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1596,Z6638,Z1596,Z1596⟩,(R u49 Z2523 49),Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1098,(R (R Z5746 u48 48) u112 112),Z1098,Z1098⟩,⟨Z1884,Z7004,Z1884,Z1884⟩,Z2801⟩,⟨⟨Z277,Z4774,Z277,Z277⟩,⟨Z1212,Z6120,Z1212,Z1212⟩,⟨Z2061,Z7475,Z2061,Z2061⟩,(R u126 (R u90 Z2990 90) 126)⟩,⟨⟨(R Z480 u26 26),(R Z5138 u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1471,Z6396,Z1471,Z1471⟩,⟨(R u45 Z2299 45),Z7778,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5402,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1614,Z6784,Z1614,Z1614⟩,(R u113 Z2556 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4112 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R (R Z5828 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1955,Z7140,Z1955,Z1955⟩,Z2831⟩,⟨⟨Z331,(R Z4865 u124 124),Z331,Z331⟩,⟨(R Z1278 u26 26),(R Z6188 u88 88),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2097 u112 112),Z7533,(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u107 Z556 107),Z5201,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1517,(R Z6458 u88 88),Z1517,Z1517⟩,(R u109 Z2327 109),Z3456⟩,⟨⟨Z958,(R (R (R Z5483 u48 48) u86 86) u112 112),Z958,Z958⟩,⟨(R u16 Z1639 16),Z6833,(R u16 Z1639 16),(R u16 Z1639 16)⟩,Z2626,Z3675⟩⟩,⟨⟨⟨Z179,(R (R Z4403 u48 48) u112 112),Z179,Z179⟩,⟨Z1161,Z5972,Z1161,Z1161⟩,⟨Z1985,Z7239,Z1985,Z1985⟩,(R u64 Z2851 64)⟩,⟨⟨Z353,(R (R Z4997 u48 48) u112 112),Z353,Z353⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z6304 u88 88),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨Z2178,(R Z7574 u88 88),Z2178,Z2178⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R u109 Z663 109),(R (R Z5263 u48 48) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,Z6574,Z1578,Z1578⟩,(R u49 Z2505 49),Z3506⟩,⟨⟨Z999,Z5547,Z999,Z999⟩,⟨Z1778,Z6902,Z1778,Z1778⟩,(R Z2678 u124 124),Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22430 ok22430)
