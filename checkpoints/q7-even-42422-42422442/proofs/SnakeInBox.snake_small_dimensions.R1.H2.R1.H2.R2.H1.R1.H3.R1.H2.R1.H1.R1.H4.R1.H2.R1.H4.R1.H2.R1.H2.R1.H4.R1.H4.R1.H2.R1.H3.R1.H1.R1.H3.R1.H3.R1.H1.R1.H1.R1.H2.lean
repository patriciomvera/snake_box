import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s38337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523833451) (lf 140748494716964) (lf 57349)) (node (lf 1302683) (lf 98967590559796) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 105563719991326) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 122606553661476) (lf 1663131) (lf 1663131))) (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282290311) (lf 7084261372214724771856) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 927840490828185652) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 765699906710355976) (lf 1925283) (lf 1925283))) (node (node (lf 13892706443) (lf 3359031) (lf 13892706443) (lf 13892706443)) (node (lf 96768433111182) (lf 1080947480969052184) (lf 96768433111182) (lf 96768433111182)) (node (lf 8781650092016033906830) (lf 9371954894725486215220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 140746884104204) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371454885892) (lf 3309923) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 139646432772124) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 131954818023496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488242360368) (lf 765703206855852070) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1204363) (lf 139104664527069) (lf 7674638261661448142890) (lf 1204363)) (node (lf 999887088878043278) (lf 13087719478) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 106115221553312) (lf 9372080983420424912926) (lf 106115221553312) (lf 106115221553312)) (node (lf 14832804045) (lf 1004400584444756004) (lf 14832804045) (lf 14832804045))) (node (node (lf 900803498022609030) (lf 3522833) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786647049) (lf 1144008873016803344) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 918844286689706056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906709733) (lf 6789149491433807593480) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605734408) (lf 3506497) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16174686381) (lf 1143997876691861528) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395921) (lf 8855364996966898057270) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091597) (lf 8781532962685419290638) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1677910023) (lf 3277173) (lf 1677910023) (lf 1677910023)) (node (lf 101717107957927) (lf 1135007169977434140) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 9298113889528636407886) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419314353) (lf 882802294725836848) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4630814725) (lf 141304358953199) (lf 8781587024572645507120) (lf 4630814725)) (node (lf 1008911880453079184) (lf 13691543628) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681079912863791333380) (lf 927841584031383592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 1044957720908464176) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3359007) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 8265006115321614434320) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 14228488276) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6912794663) (lf 1153029265873731592) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559497) (lf 3490125) (lf 114910844559497) (lf 114910844559497)) (node (lf 100617462112403) (lf 105563317338136) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085556937) (lf 109964048269376) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856897103) (lf 7674584206371291693076) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10330428896601853558792) (lf 107212047613968) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 16107044892) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288981) (lf 9372081013107238862932) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 936856485370658884) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617368583) (lf 1157564759124345056) (lf 1153049060304551992) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 7084234350616960499728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 954876376337989672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827427) (lf 6124949611188743929864) (lf 827427) (lf 827427))) (node (node (lf 918828891447050372) (lf 3326247) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 792728653582860428) (lf 113259361976336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 7822284277342989189172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957033582820) (lf 792721504743063564) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12013723795) (lf 3490135) (lf 12013723795) (lf 12013723795)) (node (lf 3825639461) (lf 138548666662936) (lf 3825639461) (lf 3825639461)) (node (lf 696403) (lf 131954281152576) (lf 696403) (lf 696403)) (node (lf 140203773452495) (lf 9002839851673342902292) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119307817394313) (lf 1335324) (lf 119307817394313) (lf 119307817394313)) (node (lf 16845791403) (lf 1135001674701570078) (lf 16845791403) (lf 16845791403)) (node (lf 1007699) (lf 1004417075240370184) (lf 1007699) (lf 1007699)) (node (lf 1135041812513980596) (lf 7674593222366639472676) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 90119) (lf 2072827) (lf 1153049058962374692) (lf 90119)) (node (lf 1946329101) (lf 1409187) (lf 1946329101) (lf 1946329101)) (node (lf 1432179870104207390) (lf 112160789856286) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 6510321741) (lf 122607358967856) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605864921497911300) (lf 3293449) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 864770297587630096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754491495030974873608) (lf 1135006073687605300) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8929278100447367282850) (lf 936836692550746120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7600770206283894702214) (lf 3211577) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130853696225422) (lf 711652306692849688) (lf 130853696225422) (lf 130853696225422)) (node (lf 62127843434573) (lf 139650057355316) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788193594314408036) (lf 1153035863212032012) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117110136283283) (lf 3244397) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 112161729380380) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002017000365523092) (lf 8855365009061525962828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 936839992696242214) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1597587) (lf 1153060609606910172) (lf 1153019372953288752) (lf 1597587)) (node (lf 106113677910169) (lf 1144014369366392867) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027619828400288) (lf 131952938975272) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 794719) (lf 1099000915631702052) (lf 794719) (lf 794719))) (node (node (lf 2885787659) (lf 3227925) (lf 2885787659) (lf 2885787659)) (node (lf 57727112224777) (lf 8855247882485865283600) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214667) (lf 927853684967718988) (lf 5302214667) (lf 5302214667)) (node (lf 16443613413) (lf 6789194527430081380360) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059469) (lf 3195205) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766673) (lf 954857689203769368) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843385361) (lf 8265096208204882935862) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127590573) (lf 738678309751390228) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691241495) (lf 3219847) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 927851479636181020) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023641) (lf 131955220676686) (lf 2023641) (lf 2023641)) (node (lf 9445818464107209818288) (lf 1071953479075741744) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 13221568645) (lf 1153061708850118878) (lf 1153051258790969392) (lf 13221568645)) (node (lf 319523) (lf 1008922875703066708) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 1144014369366392872) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474209) (lf 1099000916571226162) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9887797105876965343236) (lf 3490079) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1400971) (lf 9371810759746200797200) (lf 1400971) (lf 1400971)) (node (lf 114912724082829) (lf 1144037462198173792) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674638247921714299016) (lf 3457359) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 8265060162915189489688) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 112163071557696) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503584177088541573222) (lf 1153011674492731412) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10330573028832560971784) (lf 13087408144) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 810734797835272222) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288921) (lf 138554572243056) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101522781798452) (lf 1044949473497514064) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 11208302727) (lf 1157564758318907584) (lf 1062963868517138494) (lf 11208302727)) (node (lf 125905692565637) (lf 8855121781696298680336) (lf 125905692565637) (lf 125905692565637)) (node (lf 6912860231) (lf 1080980466318344232) (lf 6912860231) (lf 6912860231)) (node (lf 106994141370981130044981282) (lf 1152998479547695112) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789811215) (lf 3260715) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 9371954874934276915216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556295) (lf 9298059832039456702516) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957033566408) (lf 1044923083876270092) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 15944596496403) (lf 3440987) (lf 15944596496403) (lf 15944596496403)) (node (lf 3557072917) (lf 918821190502694940) (lf 3557072917) (lf 3557072917)) (node (lf 1728707) (lf 8265060189303468556360) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 747687708834709540) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7969822190145161576596) (lf 86865915215902) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16778608794) (lf 8264952079822667284510) (lf 16778608794) (lf 16778608794)) (node (lf 1007643) (lf 1004399483322499084) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 1153018272770555942) (lf 1106053)) (node (lf 10551960982613777399830) (lf 12080021539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592305) (lf 8855392005370522796062) (lf 4362592305) (lf 4362592305)) (node (lf 8389369941) (lf 122609506451536) (lf 8389369941) (lf 8389369941))) (node (node (lf 110511187370119) (lf 3244301) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241189) (lf 810742500590780432) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 927841590339813430) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 140748226887688) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854089) (lf 3326269) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446953) (lf 86871619387416) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523123217) (lf 7822320307239519846454) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091627) (lf 87970460188686) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136283269) (lf 3285391) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796967) (lf 1409052) (lf 31339772796967) (lf 31339772796967)) (node (lf 680007) (lf 8855446073854818779212) (lf 680007) (lf 680007)) (node (lf 141303419363505) (lf 828755800662409258) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1409359877) (lf 69827243729007) (lf 1153022671488221232) (lf 1409359877)) (node (lf 123708011454623) (lf 954870336271843392) (lf 123708011454623) (lf 123708011454623)) (node (lf 1614019) (lf 900818886352863272) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 122606687076390) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 3408153) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999369) (lf 8264961079325340647440) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 1144026467081896012) (lf 15772278987) (lf 15772278987)) (node (lf 16443547813) (lf 7674647250169005228040) (lf 16443547813) (lf 16443547813))) (node (node (lf 114909770817679) (lf 3342661) (lf 114909770817679) (lf 114909770817679)) (node (lf 1080969475564863632) (lf 1135001674298916888) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178595533) (lf 123157516910646) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368016167084) (lf 828750302298963988) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12282175639) (lf 3359103) (lf 12282175639) (lf 12282175639)) (node (lf 1107986675685179542) (lf 13690830876) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1728663) (lf 123159530176596) (lf 1728663) (lf 1728663)) (node (lf 8255348851) (lf 1098976176351641650) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 11074183301) (lf 141304359002305) (lf 1153055656971763762) (lf 11074183301)) (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 954868679756480552) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191888) (lf 122609505796158) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 112711552835723) (lf 3227941) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577771) (lf 8265042144118633463824) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 16912842876) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 720654015100207116) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 113259898847256) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 113262583201856) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192058063) (lf 765693304674533396) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715631349911) (lf 11544059932) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288719513) (lf 927828389891735582) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368537) (lf 1004392885984198664) (lf 14564368537) (lf 14564368537)) (node (lf 139104664576213) (lf 1062977066146562152) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 9003056057440805912656) (lf 13355835527)) (node (lf 1026915284114751620) (lf 94567663894544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 1135030259721961512) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 1152999579059339272) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365067) (lf 3211569) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040468651) (lf 711652306021744664) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465358) (lf 113261777895476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960523) (lf 6494001588452941152268) (lf 7449960523) (lf 7449960523))) (node (node (lf 29139004497941) (lf 3408225) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 98959536488476) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 8855365006862502707272) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 828752502127525924) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269787) (lf 10940039198) (lf 1269787) (lf 1269787)) (node (lf 8389140533) (lf 7600878300367170224158) (lf 8389140533) (lf 8389140533)) (node (lf 2056413) (lf 140752454778892) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 6789203550022498926628) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597573) (lf 8389566573) (lf 140748628934694) (lf 1597573)) (node (lf 88521357615247) (lf 954870335600754742) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115288670369) (lf 123155906297886) (lf 106115288670369) (lf 106115288670369)) (node (lf 8389369885) (lf 17181179987) (lf 8389369885) (lf 8389369885))) (node (node (lf 110511187435657) (lf 3408145) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833174537) (lf 927836090902626320) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769540) (lf 1135007173199233078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693605) (lf 7674584199774221926408) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398541) (lf 3375425) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369155863667154984) (lf 864774695634141208) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53331750395977) (lf 112162400469046) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 1153018271159943182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087049461892) (lf 3482023) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 12080021532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778263) (lf 139651667968076) (lf 778263) (lf 778263)) (node (lf 141303419347153) (lf 140748898172970) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 2483134469) (lf 14093884496544365527102) (lf 140749300023344) (lf 2483134469)) (node (lf 123708011454609) (lf 927851487487967304) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412161093) (lf 1080962874132037672) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1004403883784994864) (lf 1843297) (lf 1843297))) (node (node (lf 10403045515) (lf 3375389) (lf 10403045515) (lf 10403045515)) (node (lf 1342130965958639626) (lf 9371765723749927010320) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 42336231399437) (lf 1135020367338766414) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944167) (lf 936823494652968968) (lf 7449944167) (lf 7449944167))) (node (node (lf 97317584773261) (lf 3539273) (lf 97317584773261) (lf 97317584773261)) (node (lf 92487031301390908245950482) (lf 98966247473176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858284177) (lf 7600959383852160712768) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007367613317292) (lf 1062937482922655764) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282224791) (lf 3473791) (lf 12282224791) (lf 12282224791)) (node (lf 31339772813353) (lf 14227767324) (lf 31339772813353) (lf 31339772813353)) (node (lf 1630359) (lf 9298239993616737894484) (lf 1630359) (lf 1630359)) (node (lf 16443662515) (lf 1098979474886524984) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1105927) (lf 141304224686305) (lf 140749836894264) (lf 1105927)) (node (lf 55528894308389) (lf 16913031292) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 954873077803057192) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397715736690848) (lf 140752455336016) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 112711552835717) (lf 3211559) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 8265060158517142978576) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 7822239241346715402292) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282160193960349040680) (lf 720657313635139596) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3422773267) (lf 3359063) (lf 3422773267) (lf 3422773267)) (node (lf 3557187621) (lf 9371900836136794882072) (lf 3557187621) (lf 3557187621)) (node (lf 8855378520966094717072) (lf 9298113881832055013440) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194319) (lf 1153018271562596372) (lf 16175194319) (lf 16175194319))) (node (node (lf 119307817394325) (lf 116559171977244) (lf 119307817394325) (lf 119307817394325)) (node (lf 101717040857240) (lf 918828892587393054) (lf 101717040857240) (lf 101717040857240)) (node (lf 761931) (lf 122604673810440) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 140753327358060) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1122313) (lf 3293443) (lf 1122313) (lf 1122313)) (node (lf 10846928731713944436742) (lf 9663905808) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1646665) (lf 17046683688) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 7674512142180183867400) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431687) (lf 3195187) (lf 113809185431687) (lf 113809185431687)) (node (lf 11476983951) (lf 900803493189877784) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297862) (lf 116560312827956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 7674638245168773726220) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509573) (lf 3514795) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573461) (lf 123151745089564) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 9298113886230101524552) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695729) (lf 1044925284241702948) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080595987) (lf 327715) (lf 2080595987) (lf 2080595987)) (node (lf 173731159212084) (lf 100066161770526) (lf 173731159212084) (lf 173731159212084)) (node (lf 1826971) (lf 140752454795278) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365750) (lf 8560118002699601379364) (lf 1144050111280365750) (lf 1144050111280365750)))))) (node (node (node (node (node (lf 90117) (lf 17114833147) (lf 8560226089090658467876) (lf 90117)) (node (lf 1269907) (lf 112161730093132) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 9298023791147809767454) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 122606687879206) (lf 2056347) (lf 2056347))) (node (node (lf 40134926016521) (lf 3547567) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503646887) (lf 8264852992934283558928) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 954862088592457780) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 792721504474628104) (lf 1990851) (lf 1990851))) (node (node (lf 10671480967) (lf 3424567) (lf 10671480967) (lf 10671480967)) (node (lf 130853696258214) (lf 10200776728) (lf 130853696258214) (lf 130853696258214)) (node (lf 1712209) (lf 131953475846196) (lf 1712209) (lf 1712209)) (node (lf 68727060930667) (lf 8707800028486463782924) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83418980840616371656237060) (lf 3342691) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 828761849185206420) (lf 98967589650460) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8117540287063797563540) (lf 138551887888456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312604388730732592) (lf 792724804620124198) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1335435) (lf 9445872513900345131228) (lf 1153018273038991402) (lf 1335435)) (node (lf 999887088878010510) (lf 1135007169977434147) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 140750441873584) (lf 105564659515432) (lf 140750441873584) (lf 140750441873584)) (node (lf 16980353237) (lf 1004403882979688484) (lf 16980353237) (lf 16980353237))) (node (node (lf 900803498022609028) (lf 3358995) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57727649128485) (lf 6715425569931664982032) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 1080973873275338824) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 7674593206973476683784) (lf 16443580645) (lf 16443580645))) (node (node (lf 79724190736521) (lf 3522881) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460881) (lf 819749700382408728) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418129) (lf 113261912113206) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091565) (lf 8781587005880947834894) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691192343) (lf 3252619) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 1144014369366392860) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777875) (lf 9371900865823608832078) (lf 1777875) (lf 1777875)) (node (lf 141303419117745) (lf 936845490254381104) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 9463472261) (lf 9445881521099734106334) (lf 9002947953457562779696) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 13691805772) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681115941660810297348) (lf 1008906378532012072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 1062972119417978928) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 15944059559941) (lf 3408159) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772000427) (lf 8855301925681393827856) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 1144030865128407124) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844690577) (lf 3359055) (lf 114910844690577) (lf 114910844690577)) (node (lf 133602945179827) (lf 9298023787849274884120) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178579145) (lf 7600977398250670227520) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574799) (lf 8560027921910960783380) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573011789929414664) (lf 107213927612432) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953542185) (lf 16912449564) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 131956428636256) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415253) (lf 1044942876427747396) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4765048839) (lf 1157564759124345024) (lf 1153051259327840312) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 7526956208386795044880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 1080977167783411752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 6493884492663606050824) (lf 876647) (lf 876647))) (node (node (lf 918828891648401540) (lf 3162411) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693907620) (lf 116557896908816) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 105565196386356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110461640) (lf 828750301762093068) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013756563) (lf 3539287) (lf 12013756563) (lf 12013756563)) (node (lf 3825639445) (lf 139648178307096) (lf 3825639445) (lf 3825639445)) (node (lf 942163) (lf 138551351017536) (lf 942163) (lf 942163)) (node (lf 17114718439) (lf 1153022669609173012) (lf 17114718439) (lf 17114718439))) (node (node (lf 119309428007049) (lf 548892) (lf 119309428007049) (lf 119309428007049)) (node (lf 11946770586) (lf 1144008873956327454) (lf 11946770586) (lf 11946770586)) (node (lf 679963) (lf 1044957718224109576) (lf 679963) (lf 679963)) (node (lf 1135041812513849524) (lf 8560036937906308562980) (lf 1135041812513849524) (lf 1135041812513849524))))) (node (node (node (node (lf 155655) (lf 17114816755) (lf 1153055656032239652) (lf 155655)) (node (lf 10478164980977407000588) (lf 1409091) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1432213955031851062) (lf 7822347315643144585246) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 8389402717) (lf 122607895838776) (lf 8389402717) (lf 8389402717))) (node (node (lf 79791760605869319544422404) (lf 3326217) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 900799095143464976) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 1144013272942362676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876069) (lf 1044923083607834632) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3178813) (lf 1187857) (lf 1187857)) (node (lf 130853293572238) (lf 6641539518842936737816) (lf 130853293572238) (lf 130853293572238)) (node (lf 44535523155985) (lf 7822284278442500816950) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429734148749317144652) (lf 1153051256375050252) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 99516071190661) (lf 3260781) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 113261241024540) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 729159) (lf 113263388508236) (lf 729159) (lf 729159)) (node (lf 141303419363561) (lf 1044926383753330726) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 7158066364012550996100) (lf 1139548161054703836) (lf 828759092620623920) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 1144014369366499382) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027619828400288) (lf 1409064) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 778319) (lf 140752454975524) (lf 778319) (lf 778319))) (node (node (lf 5033271307) (lf 3277077) (lf 5033271307) (lf 5033271307)) (node (lf 31339370061833) (lf 98965710602256) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214411) (lf 1080976072298594380) (lf 13893214411) (lf 13893214411)) (node (lf 15906676933) (lf 7674638242969750470664) (lf 15906676933) (lf 15906676933))) (node (node (lf 88520417992841) (lf 3227973) (lf 88520417992841) (lf 88520417992841)) (node (lf 132504104607917) (lf 1008900884732313624) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192721) (lf 116560447045686) (lf 62128917192721) (lf 62128917192721)) (node (lf 130307497500845) (lf 747685509006147604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268893331) (lf 3375485) (lf 10268893331) (lf 10268893331)) (node (lf 828762948696850582) (lf 13422362652) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1777815) (lf 138552290541646) (lf 1777815) (lf 1777815)) (node (lf 9445818464106941382832) (lf 1098975076840013872) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 10000375941) (lf 1148555360443678942) (lf 1153052358302613552) (lf 10000375941)) (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 900825483422728232) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345441489) (lf 122607895035960) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9887797112474035109892) (lf 3522847) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1925291) (lf 7527172381168909221904) (lf 1925291) (lf 1925291)) (node (lf 130305886871749) (lf 16107536496) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577847527) (lf 1153035862943596552) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674638256168252850316) (lf 3490127) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16308953267) (lf 8855355973274968883224) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579089) (lf 7822347334334842257472) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735787) (lf 6789149498030877360148) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520954929301) (lf 10939990040) (lf 88520954929301) (lf 88520954929301)) (node (lf 11511056563710617616424) (lf 864777994169024542) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 5973286937) (lf 139654083887216) (lf 5973286937) (lf 5973286937)) (node (lf 13724904574675183108148) (lf 1062963872007028816) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13355786375) (lf 1157563658807279808) (lf 140751447654462) (lf 13355786375)) (node (lf 125906229436549) (lf 83572547584016) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893181639) (lf 14227767336) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 720654014831771656) (lf 1892581) (lf 1892581))) (node (node (lf 43432789794827) (lf 3309867) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062946280693858444) (lf 131951059927056) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028197556239) (lf 112162266251316) (lf 61028197556239) (lf 61028197556239)) (node (lf 1925227) (lf 1062937482385784844) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074131) (lf 3539291) (lf 46730922074131) (lf 46730922074131)) (node (lf 7852171301) (lf 954849988058529820) (lf 7852171301) (lf 7852171301)) (node (lf 1990867) (lf 8855355999663247949896) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 765702107344224292) (lf 1974385) (lf 1974385))) (node (node (lf 7969822186296669536392) (lf 810737553727979550) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 137450900242586) (lf 98966650126366) (lf 137450900242586) (lf 137450900242586)) (node (lf 104576584825608356753915930) (lf 1004403881369075724) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800691) (lf 7674638258362913259556) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 7674674288259443916838) (lf 1138821)) (node (lf 10551960982613777399822) (lf 12080930868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356228145) (lf 116558836432926) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820701) (lf 127558315409512) (lf 6241820701) (lf 6241820701))) (node (node (lf 84122371432581) (lf 3260685) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061863) (lf 819749699845537808) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668906181) (lf 954863188104085558) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258149) (lf 6125057697579801018376) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398543) (lf 3244351) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695639569) (lf 9297870665461944008728) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192783) (lf 109963377180726) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 936836692953399310) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810731505810817156) (lf 3375473) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930791) (lf 138550008840220) (lf 34638441930791) (lf 34638441930791)) (node (lf 974931) (lf 123158993305676) (lf 974931) (lf 974931)) (node (lf 141303419347177) (lf 882798996190953514) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 2483101701) (lf 69827243663423) (lf 936845484885524528) (lf 2483101701)) (node (lf 106113677861009) (lf 12886237248) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630403) (lf 918833285130780712) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 1044957720237375526) (lf 1827023) (lf 1827023))) (node (node (lf 10403029131) (lf 3424537) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 8855256889685120040976) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 954876382243618894) (lf 13893197963) (lf 13893197963)) (node (lf 15369543845) (lf 7674674271766769500168) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417976457) (lf 3375433) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 1144008873553674264) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 131953610063926) (lf 114912858316945) (lf 114912858316945)) (node (lf 8855504637150434525356) (lf 882793497827508244) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 1135019264605519900) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827015) (lf 9298167936022699835476) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 101165807681592) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221666949) (lf 141304358904033) (lf 1044936275599540280) (lf 13221666949)) (node (lf 1400995) (lf 16107462768) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 1008911876090232872) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 127558314950718) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 95117487743109) (lf 3260709) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 8855337954478412857360) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 17047060606) (lf 130306155323533) (lf 130306155323533)) (node (lf 15503777959) (lf 7674485122781442850828) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (node (lf 3825639475) (lf 8855392002071987912728) (lf 3825639475) (lf 3825639475)) (node (lf 132506252353681) (lf 9298086860234290741312) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 7674611227969055965204) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094462601) (lf 98966985670684) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 954849988058611742) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272265) (lf 1004393985495842824) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576181) (lf 1071984265401319528) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11208417415) (lf 3227907) (lf 1153049061915164752) (lf 11208417415)) (node (lf 1026919682161262724) (lf 864770297587531792) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893165191) (lf 1144037459110920232) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 720657313366704136) (lf 1876131) (lf 1876131))) (node (node (lf 9731956875) (lf 3244337) (lf 9731956875) (lf 9731956875)) (node (lf 11879637135) (lf 83565568294936) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 9298086853637220974644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 8560036924712169029644) (lf 7449960491) (lf 7449960491))) (node (node (lf 46731190542357) (lf 3440993) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025331) (lf 100059182333980) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632900) (lf 9371873840927309676616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 90170691403812) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080612379) (lf 13087522846) (lf 2080612379) (lf 2080612379)) (node (lf 8389140509) (lf 7822239229252087496734) (lf 8389140509) (lf 8389140509)) (node (lf 1810587) (lf 122606285078542) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 1153019372147982372) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347548) (lf 8560226090190170095654) (lf 1138823)) (node (lf 88521357582479) (lf 12214255651) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197695665) (lf 131951999451166) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305045) (lf 17181696160) (lf 15101305045) (lf 15101305045))) (node (node (lf 684626317392527492) (lf 3440913) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999399) (lf 1080958478233501712) (lf 57728185999399) (lf 57728185999399)) (node (lf 7969930299079227113608) (lf 1144014372453990454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564549) (lf 8560027915313891016712) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389073414974177288) (lf 3408193) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1369155863667154960) (lf 954846689523728408) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 62127843418185) (lf 9298077847537477845046) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091621) (lf 7674674275065304383502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087250813060) (lf 3506545) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104703966975552176150) (lf 918834384642424860) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974919) (lf 8265096221399022469198) (lf 974919) (lf 974919)) (node (lf 141303419347121) (lf 801737501433020464) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4630618117) (lf 14093884494345342271550) (lf 1153029268558086192) (lf 4630618117)) (node (lf 864779649745617040) (lf 954873085252239432) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55530505183301) (lf 12080021544) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 116010288398384) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3391773) (lf 11476787339) (lf 11476787339)) (node (lf 1342130965958639626) (lf 7379562399781945344016) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 51132458639373) (lf 1144027566593523790) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047274535) (lf 140746615668744) (lf 7047274535) (lf 7047274535))) (node (node (lf 114909770817677) (lf 3375437) (lf 114909770817677) (lf 114909770817677)) (node (lf 11289920812058490978322) (lf 100065759117336) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132506252353743) (lf 7822320312737077985344) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 140748226986004) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 3506559) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813337) (lf 1135023662652096540) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023575) (lf 9372026969911710318676) (lf 2023575) (lf 2023575)) (node (lf 16577880243) (lf 140749837697080) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1006706695) (lf 141304224686273) (lf 8560226100085774745656) (lf 1006706695)) (node (lf 10773132748219717271556) (lf 17047249022) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670172896167502018) (lf 1080973869248479272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 140753059438696) (lf 843877) (lf 843877))) (node (node (lf 774698310208405636) (lf 3227943) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 8855355968876922372112) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 8264961099116549947444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 6493920523659648335884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 82814444134824463330082835) (lf 3408215) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3557187605) (lf 8855446045267516456984) (lf 3557187605) (lf 3557187605)) (node (lf 8855446076609906966672) (lf 9371900858127027437632) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773485263) (lf 6789203541226405904404) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 101715094446217) (lf 116553870237724) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897432) (lf 954857689606422558) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007709) (lf 936823494854443016) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 140753461575790) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144912192706764834) (lf 1134986279256293392) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 40136939708425) (lf 819754099771097140) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 1153002877594271752) (lf 1892515) (lf 1892515))) (node (node (lf 10671497359) (lf 3227955) (lf 10671497359) (lf 10671497359)) (node (lf 16040419495) (lf 918817891967795224) (lf 16040419495) (lf 16040419495)) (node (lf 8191291231262545068174) (lf 9298113875234985246772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 8560081960708442816524) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 3539297) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 131948911853596) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 9371900862525073948744) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992464) (lf 1071946882005975076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080595979) (lf 1335336) (lf 2080595979) (lf 2080595979)) (node (lf 173731159212060) (lf 7527136360068471586846) (lf 173731159212060) (lf 173731159212060)) (node (lf 2056403) (lf 122606285127700) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 8707691955289546227748) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 155653) (lf 16980599027) (lf 8707800041680603316260) (lf 155653)) (node (lf 1269899) (lf 112163273670732) (lf 1269899) (lf 1269899)) (node (lf 69823350956063) (lf 7822320294045380313118) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 122606956314666) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40134926082057) (lf 3211529) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503515783) (lf 86871082516496) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877828) (lf 1080962878159061044) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 828750301493657608) (lf 1990819) (lf 1990819))) (node (node (lf 13892706439) (lf 3506487) (lf 13892706439) (lf 13892706439)) (node (lf 1071953479747289230) (lf 1134990677302804504) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523156041) (lf 9372026952319524274228) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722662989) (lf 8781587004781436207116) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 99516071190675) (lf 3178857) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 100067101294620) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834406036) (lf 139651399532616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 828753601639153702) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1597579) (lf 1153060609606975724) (lf 7674674290458467172394) (lf 1597579)) (node (lf 999886538786652302) (lf 1135007169977540662) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441873568) (lf 112161729380392) (lf 140750441873568) (lf 140750441873568)) (node (lf 16980353229) (lf 122606552858660) (lf 16980353229) (lf 16980353229))) (node (node (lf 1138699) (lf 3391763) (lf 1138699) (lf 1138699)) (node (lf 31338833158153) (lf 7084360451406527102992) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 13423181896) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477))) (node (node (lf 88520417992845) (lf 3547567) (lf 88520417992845) (lf 88520417992845)) (node (lf 16174817457) (lf 900814493675225112) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 9298086854736732602422) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057627309) (lf 1153035863346249742) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080563219) (lf 3449251) (lf 2080563219) (lf 2080563219)) (node (lf 135802102669491) (lf 954868679756480540) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827033) (lf 8855446074954330406990) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014896) (lf 1044931881311469616) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 10000343173) (lf 1153061709118619870) (lf 1153035865627951152) (lf 10000343173)) (node (lf 1008911880453030032) (lf 13825761358) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115943859833552900) (lf 12214255656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474257) (lf 1071979318672736304) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42333143965709) (lf 3440927) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234443) (lf 105562780467216) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 15033794656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375))) (node (node (lf 6493974569610265067656) (lf 3408207) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12148170899) (lf 7822320290746845429784) (lf 12148170899) (lf 12148170899)) (node (lf 114912724066449) (lf 8265060184905422045248) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438324303) (lf 8707601874500905631764) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10330573028832560988180) (lf 900827137522073616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542169) (lf 17046683676) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385241) (lf 138553498501216) (lf 5973385241) (lf 5973385241)) (node (lf 68727329300565) (lf 1062957274937262148) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 9597689991) (lf 1157564759124213952) (lf 1153055657374416952) (lf 9597689991)) (node (lf 99517413499013) (lf 7822104113566684741648) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 13825065000) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 7674476113383164837896) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3195179) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 8855446040869469945872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 7822320306140008218676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108541542600) (lf 87970325970956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852204085) (lf 86864103194652) (lf 7852204085) (lf 7852204085)) (node (lf 679955) (lf 139650862661696) (lf 679955) (lf 679955)) (node (lf 16040911055) (lf 7674728321559367811092) (lf 16040911055) (lf 16040911055))) (node (node (lf 6789122479188201341064) (lf 1597468) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16778674346) (lf 7084360459103108497438) (lf 16778674346) (lf 16778674346)) (node (lf 1007691) (lf 140752454746120) (lf 1007691) (lf 1007691)) (node (lf 1103514964915290292) (lf 1153012775078117412) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 155659) (lf 17114816747) (lf 6789194543922755797030) (lf 155659)) (node (lf 1302559) (lf 1597612) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 113260301500446) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 14966587454) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432583) (lf 3178765) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174565) (lf 954842291477217296) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 900819992575541302) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726437) (lf 1062937482117349384) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3244349) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 6715326495137909162008) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 105565330604086) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429788191944845590604) (lf 7674512145478718750734) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117108257235077) (lf 3342701) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 116559775957020) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 9371873843126332932172) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 1062940782262845478) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1089541) (lf 1153060609204256988) (lf 7674674293757002055728) (lf 1089541)) (node (lf 106113677910161) (lf 1144021519950659638) (lf 106113677910161) (lf 106113677910161)) (node (lf 1597507) (lf 138550008840232) (lf 1597507) (lf 1597507)) (node (lf 1040479) (lf 1004399485067329574) (lf 1040479) (lf 1040479))) (node (node (lf 2885804043) (lf 3293461) (lf 2885804043) (lf 2885804043)) (node (lf 57728186064937) (lf 9371756716550672252944) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772262603) (lf 13691617356) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 8560081958509419560968) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059465) (lf 3260741) (lf 114908697059465) (lf 114908697059465)) (node (lf 132503030833297) (lf 1080958478770372632) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858317001) (lf 9298113876334496874550) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127393965) (lf 792721505279934484) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671562903) (lf 3391869) (lf 10671562903) (lf 10671562903)) (node (lf 1107986675685277862) (lf 927853678659469340) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1728711) (lf 139651802185806) (lf 1728711) (lf 1728711)) (node (lf 9445818463007429755056) (lf 140749300826160) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 11074117765) (lf 141304359002353) (lf 1153055656837546032) (lf 11074117765)) (node (lf 417827) (lf 14228676692) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 918839882200645672) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345441441) (lf 1044957721445335096) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 95117487743115) (lf 3178789) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 7600959357463881646096) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 1135039059036438640) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911047) (lf 1153049057083326472) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252850312) (lf 3539279) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16308920467) (lf 112160387203096) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353737) (lf 8265069192104676802624) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 7674593213570546450452) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715094462613) (lf 13087473688) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 900806791724859422) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272277) (lf 139654889193596) (lf 15101272277) (lf 15101272277)) (node (lf 112434676543674628493180980) (lf 1071971071261786192) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 10134610055) (lf 3162371) (lf 140753058463806) (lf 10134610055)) (node (lf 810742502000967812) (lf 711647907975233552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503794375) (lf 1144030862041055272) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 7674485120582419595272) (lf 1925349) (lf 1925349))) (node (node (lf 43432789794823) (lf 3326251) (lf 43432789794823) (lf 43432789794823)) (node (lf 11879669927) (lf 138548129792016) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465414) (lf 9298077846437966217268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 140748226920460) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509587) (lf 3318163) (lf 46731190509587) (lf 46731190509587)) (node (lf 7852171285) (lf 10603446300) (lf 7852171285) (lf 7852171285)) (node (lf 1728659) (lf 112163608428616) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 792723705108496420) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969822190145161576584) (lf 954852741804097566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 137450900242586) (lf 9297969747952281223198) (lf 137450900242586) (lf 137450900242586)) (node (lf 1827037) (lf 122604942245900) (lf 1827037) (lf 1827037)) (node (lf 8523800631) (lf 8560081973902582349860) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 8560118003799113007142) (lf 1204357)) (node (lf 10551960982613777367054) (lf 12080144436) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362543153) (lf 9298113863140357341214) (lf 4362543153) (lf 4362543153)) (node (lf 8389369933) (lf 129757338665068) (lf 8389369933) (lf 8389369933))) (node (node (lf 110510650499205) (lf 3293455) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786663433) (lf 900814493138354192) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 1080963977670688822) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 6493992579054663139336) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175837705) (lf 3326271) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446929) (lf 810731499300388888) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412305) (lf 9298059833138968330294) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639757) (lf 1071944681774759950) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954846693886673028) (lf 3408241) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65425170178103) (lf 139649520484380) (lf 65425170178103) (lf 65425170178103)) (node (lf 679959) (lf 131955086458956) (lf 679959) (lf 679959)) (node (lf 132507057856721) (lf 936842191719497770) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4630585349) (lf 14093884496544902529118) (lf 1062946276330946608) (lf 4630585349)) (node (lf 123705863905425) (lf 13087801408) (lf 123705863905425) (lf 123705863905425)) (node (lf 1663171) (lf 954862082686615592) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 140752454991910) (lf 2089183) (lf 2089183))) (node (node (lf 11476770955) (lf 3490073) (lf 11476770955) (lf 11476770955)) (node (lf 163830118498314) (lf 100065222246416) (lf 163830118498314) (lf 163830118498314)) (node (lf 8634004080183119200394) (lf 1080977171810222158) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9003074085041038983332) (lf 8560117987306438590472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 97316510998665) (lf 3408201) (lf 97316510998665) (lf 97316510998665)) (node (lf 11289650596080848748562) (lf 7084360455804573614104) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 123709085573321) (lf 138550679928886) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368015970476) (lf 936836693356052500) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12282159251) (lf 3408255) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 13825064988) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 9371954912317672259668) (lf 1826967) (lf 1826967)) (node (lf 16577896691) (lf 1044936279357980728) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221798021) (lf 141304358904001) (lf 1062950674377457720) (lf 13221798021)) (node (lf 1466531) (lf 16107724912) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 12885426216) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191840) (lf 17181696062) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 112709673787525) (lf 3309861) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 109960827043856) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 1144052855360962684) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908841) (lf 8781289767206029213708) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3473749) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579237) (lf 116558433779736) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906966728) (lf 8855392024062220468288) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735759) (lf 6789194534027151147028) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954912905) (lf 109964249595932) (lf 88520954912905) (lf 88520954912905)) (node (lf 105565532897460) (lf 1008893184392364062) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101272217) (lf 1004399483054063624) (lf 15101272217) (lf 15101272217)) (node (lf 134706483601589) (lf 1099005863165591656) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 1153052360450097232) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 900799095143366672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 16107044904) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 6124985639985762959368) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365063) (lf 3309873) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040468647) (lf 94568200765464) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644899552838074382) (lf 8265096207105371308084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 7674611223571009454092) (lf 16040960235) (lf 16040960235))) (node (node (lf 46730922074117) (lf 3473761) (lf 46730922074117) (lf 46730922074117)) (node (lf 99517816152213) (lf 109955994943516) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 8855392028460266979400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 882795697656070180) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1946378259) (lf 1144021518340046878) (lf 1946378259) (lf 1946378259)) (node (lf 8389042205) (lf 8264961087021922041886) (lf 8389042205) (lf 8389042205)) (node (lf 1827019) (lf 1004403881503293454) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 828752495550857252) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1204359) (lf 141304224719085) (lf 1153035864956862502) (lf 1204359)) (node (lf 8191075032088930599054) (lf 12215148598) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197695649) (lf 138549069316126) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101305037) (lf 1004393987374891044) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379382255801213173892) (lf 3457297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 11543904272) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 918839888643194944) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564517) (lf 1153011673687425032) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605750796) (lf 3440961) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953460909) (lf 1008889885857480728) (lf 12953460909) (lf 12953460909)) (node (lf 44535388905489) (lf 9371864823832450269238) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823949) (lf 936826793187852302) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 3178869) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 954863182198259740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 8855392031758801862734) (lf 581655) (lf 581655)) (node (lf 132507057660081) (lf 828759099197292592) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483200005) (lf 115457101795695841518534718) (lf 8560226095687728234544) (lf 2483200005)) (node (lf 1008894837821472912) (lf 13423370312) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336097181701) (lf 1135006070465789992) (lf 42336097181701) (lf 42336097181701)) (node (lf 12986944728738600517712) (lf 122607358165040) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624500363) (lf 3440925) (lf 13624500363) (lf 13624500363)) (node (lf 1342130965958639626) (lf 7527136352371890192400) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928551661581) (lf 1008922876307046484) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927751) (lf 7674728314962298044424) (lf 7449927751) (lf 7449927751))) (node (node (lf 97317584773257) (lf 3391821) (lf 97317584773257) (lf 97317584773257)) (node (lf 11289920813158002606098) (lf 7379562404179991855128) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085573265) (lf 8265042170506912530496) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856929871) (lf 6567779561946705330196) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 6715326495144419672198) (lf 3539327) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558569) (lf 1144030862041055260) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002143725928598) (lf 138552693194836) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846315699) (lf 127554087092286) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2617319431) (lf 141304224555201) (lf 8707800052675719594040) (lf 2617319431)) (node (lf 10773348927599102173218) (lf 684626310076760080) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 7822338331541218279556) (lf 13422362664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876645) (lf 140753462091886) (lf 876645) (lf 876645))) (node (node (lf 918813498284261508) (lf 3260711) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577741) (lf 112159850332176) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 100067638165556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388489) (lf 6789068428839538032652) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 7852171315) (lf 123155503644696) (lf 7852171315) (lf 7852171315)) (node (lf 8855446076609906933904) (lf 8855446067257749012544) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718443) (lf 1153019371074240532) (lf 17114718443) (lf 17114718443))) (node (node (lf 119309428007061) (lf 116561319460892) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532881048) (lf 1080958479173025822) (lf 105565532881048) (lf 105565532881048)) (node (lf 761883) (lf 950373879711924232) (lf 761883) (lf 761883)) (node (lf 134705544077493) (lf 6494001601647080685604) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13745036271621) (lf 3326211) (lf 13745036271621) (lf 13745036271621)) (node (lf 10847144904496058220550) (lf 1143993478645252112) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874309) (lf 900818893063913524) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 738678308946083848) (lf 1990891) (lf 1990891))) (node (node (lf 13892722831) (lf 3277107) (lf 13892722831) (lf 13892722831)) (node (lf 16040419471) (lf 927825091356753944) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297806) (lf 9371900851529957670964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 9002803818478277361676) (lf 15772246187) (lf 15772246187))) (node (node (lf 83417800140907063963435012) (lf 3162467) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 327708) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 8855446071655795523656) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510992432) (lf 1098968479770247204) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671579283) (lf 548904) (lf 10671579283) (lf 10671579283)) (node (lf 173731159113756) (lf 7822284265248361283614) (lf 173731159113756) (lf 173731159113756)) (node (lf 1728667) (lf 1004399483859370004) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 9002839860469435924516) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 548869) (lf 16980599019) (lf 1153035864822644772) (lf 548869)) (node (lf 1946378253) (lf 1409059) (lf 1946378253) (lf 1946378253)) (node (lf 69823216672799) (lf 109961766567966) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 96767761342512) (lf 6510321749) (lf 6510321749))) (node (node (lf 79790579942186610048679940) (lf 3227913) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 819734300642836496) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135164195684672269221896) (lf 12081004596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1597603) (lf 882793497022201864) (lf 1597603) (lf 1597603))) (node (node (lf 13892837519) (lf 3522871) (lf 13892837519) (lf 13892837519)) (node (lf 130853696258190) (lf 1143997876691763224) (lf 130853696258190) (lf 130853696258190)) (node (lf 53331750412365) (lf 138550545711156) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 9002947933666353479692) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108257235091) (lf 3178861) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296319124) (lf 109962706092060) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9002984002601856041108) (lf 8265069198701746569292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 882796797167697958) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1335443) (lf 1153060609606975708) (lf 1153035865225297962) (lf 1335443)) (node (lf 88521357598865) (lf 1135014320695902262) (lf 88521357598865) (lf 88521357598865)) (node (lf 140750441808032) (lf 116559775957032) (lf 140750441808032) (lf 140750441808032)) (node (lf 1135030266232471756) (lf 1044957720103157796) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 1006739467) (lf 3178773) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999397) (lf 7600869285471334072336) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 1144024268058640456) (lf 5302231115) (lf 5302231115)) (node (lf 15638241445) (lf 7674611221371986198536) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015053) (lf 3178821) (lf 97316511015053) (lf 97316511015053)) (node (lf 16174686353) (lf 927836091439497240) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 9371873831031705026614) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590605) (lf 8781695092272004923406) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080563207) (lf 3187075) (lf 2080563207) (lf 2080563207)) (node (lf 101717107859607) (lf 12885426204) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777863) (lf 123159127523406) (lf 1777863) (lf 1777863)) (node (lf 8892402629997261095088) (lf 1062946279820984368) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11074084997) (lf 1153061709118554334) (lf 1153049059767681072) (lf 11074084997)) (node (lf 303139) (lf 13826023502) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 1135007169977434152) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890896033) (lf 140752455073840) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9887580933094851559428) (lf 3473695) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15772000427) (lf 9298023783451228373008) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114897932) (lf 1135030262943416416) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 8781587002582412951560) (lf 15638257863) (lf 15638257863))) (node (node (lf 7674566190327676371080) (lf 3440975) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16308936883) (lf 109961363914776) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 8855355995265201438784) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438291535) (lf 9002749779680795328532) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10330573028832560988168) (lf 10939924496) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339638497305) (lf 1144052852273938460) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 139653010145376) (lf 6510288969) (lf 6510288969)) (node (lf 68727329169461) (lf 1071964474192019524) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10134560903) (lf 9482770506746634698944) (lf 1044949469739221054) (lf 10134560903)) (node (lf 125906229502117) (lf 8264825971336519286800) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198343) (lf 1144027563506122792) (lf 5302198343) (lf 5302198343)) (node (lf 942187) (lf 8559919828922833928200) (lf 942187) (lf 942187))) (node (node (lf 17043571204107) (lf 3244331) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062946280693907596) (lf 123154966773776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 109963242962996) (lf 1695823) (lf 1695823)) (node (lf 131957033582792) (lf 936836692819181580) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 94568603435036) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745107) (lf 7600977402648716738632) (lf 1745107) (lf 1745107)) (node (lf 17114718415) (lf 1153035863748902932) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969714099905612644488) (lf 86864103235614) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16778674330) (lf 7822230222052832739358) (lf 16778674330) (lf 16778674330)) (node (lf 614427) (lf 122606285062156) (lf 614427) (lf 614427)) (node (lf 1135041811574325428) (lf 7674611236765148987428) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 8560081975002093977638) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 927840490224205876) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592313) (lf 8265096195010743402526) (lf 4362592313) (lf 4362592313)) (node (lf 6241820749) (lf 122608701145156) (lf 6241820749) (lf 6241820749))) (node (node (lf 110510650499207) (lf 3195149) (lf 110510650499207) (lf 110510650499207)) (node (lf 22542605918217) (lf 9664004112) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 918834391085056054) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 1071944681372106760) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854093) (lf 3277117) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416572945) (lf 7822131139562495524888) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843434569) (lf 9298023804341949300790) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429788193594314358860) (lf 792721504877281294) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 117110136316053) (lf 3162479) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930803) (lf 131952938975260) (lf 34638441930803) (lf 34638441930803)) (node (lf 729111) (lf 116561923440716) (lf 729111) (lf 729111)) (node (lf 141303419363537) (lf 140748629737510) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 872488965) (lf 2089087) (lf 8560118009296671146032) (lf 872488965)) (node (lf 123705863954577) (lf 954868685058244672) (lf 123705863954577) (lf 123705863954577)) (node (lf 565315) (lf 864790088797028392) (lf 565315) (lf 565315)) (node (lf 778271) (lf 1004403883113906214) (lf 778271) (lf 778271))) (node (node (lf 5033517067) (lf 3375385) (lf 5033517067) (lf 5033517067)) (node (lf 57727649128457) (lf 7084369458605781860368) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 1135019267827138636) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 1153018270757289992) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773263) (lf 3293509) (lf 97317584773263) (lf 97317584773263)) (node (lf 132504104607889) (lf 11543969816) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573325) (lf 9371900852629469298742) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368016167116) (lf 801728704534691860) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893319) (lf 3416479) (lf 10268893319) (lf 10268893319)) (node (lf 1107986675685277846) (lf 954875276826345500) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2023635) (lf 8855446078252865290324) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 828760198708920370) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221601413) (lf 141304359002337) (lf 1153022671622438962) (lf 13221601413)) (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 927847081589604392) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345375905) (lf 140752455139384) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112709673787531) (lf 3195173) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 7822320286348798918672) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1144046258291196016) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 1153055654153191432) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252833928) (lf 3375445) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8929043885775664726162) (lf 7822347312344609701912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085524113) (lf 8855365002464456196160) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735783) (lf 6789167512429386874900) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520954929289) (lf 10939072540) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107974297) (lf 918821190502776862) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564368585) (lf 122606285029384) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101521842143284) (lf 140751448309840) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 1153035866970128452) (lf 11208351879)) (node (lf 1026919682631049378) (lf 79167521783824) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512007) (lf 15033172008) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 8781289765007005958152) (lf 1990885) (lf 1990885))) (node (node (lf 9961593089371192508422) (lf 3178801) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879669903) (lf 139647641436176) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 7822347327737772490804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742763) (lf 7674584201973245181964) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944596496389) (lf 3375457) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740197) (lf 1134993975837704220) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 8265069196502723313736) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 801730904363253796) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7969822190145161560200) (lf 954870333990141982) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362510365) (lf 9371756724247253647390) (lf 4362510365) (lf 4362510365)) (node (lf 1810635) (lf 140746884276236) (lf 1810635) (lf 1810635)) (node (lf 17114783987) (lf 1153018272636338212) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1335429) (lf 8389615733) (lf 1153022670817132582) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 13087703092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047669808) (lf 9371900839435329765406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241755165) (lf 130856850292846) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370117) (lf 3375377) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128487) (lf 918828891647868944) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668971721) (lf 12215222326) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 6789140484234552836104) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361882121) (lf 3350935) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369129474381381648) (lf 819738698689347608) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 62127843434513) (lf 9371846809433940754486) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127639725) (lf 140748226936846) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087250813074) (lf 3457393) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638307680295) (lf 864790088797028380) (lf 34638307680295) (lf 34638307680295)) (node (lf 778311) (lf 138552156323916) (lf 778311) (lf 778311)) (node (lf 132507057856689) (lf 1044928582776586282) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1409392645) (lf 14093884496544902398014) (lf 1071953475719905328) (lf 1409392645)) (node (lf 123708011454617) (lf 918844288233209928) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 1008905279020367912) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 950360688256548912) (lf 1826975) (lf 1826975))) (node (node (lf 13624254603) (lf 3522841) (lf 13624254603) (lf 13624254603)) (node (lf 163834346430498) (lf 9297978747454954586128) (lf 163834346430498) (lf 163834346430498)) (node (lf 1679437) (lf 13825835086) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 1153022668803866632) (lf 1892455) (lf 1892455))) (node (node (lf 114908697043081) (lf 3424585) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289920813158069854242) (lf 7822230218754297856024) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 132505178595529) (lf 139650191573046) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298226494919463764140) (lf 1044923084413141012) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546503) (lf 3441023) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558581) (lf 1135020364117164060) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023623) (lf 131955623329876) (lf 2023623) (lf 2023623)) (node (lf 16846332147) (lf 1062950677867495480) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 7231862348606289805445) (lf 141304358772929) (lf 1071957873766416440) (lf 7231862348606289805445)) (node (lf 1351717) (lf 16912769148) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 927851479636181032) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 936856480203276356) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112711552868493) (lf 3162407) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 7600977371862391160848) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 7084369478396991160372) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129453998121) (lf 1152999579327774732) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3422724115) (lf 3539285) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 9298113859841822457880) (lf 64325255864371) (lf 64325255864371)) (node (lf 8265082710607389065360) (lf 116561118134336) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114734831) (lf 7674638249566820237332) (lf 17114734831) (lf 17114734831))) (node (node (lf 101715631349909) (lf 116553869975580) (lf 101715631349909) (lf 101715631349909)) (node (lf 864792845495992472) (lf 10603528222) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564270233) (lf 1004403881100640264) (lf 14564270233) (lf 14564270233)) (node (lf 139104664461525) (lf 140753058922600) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 1153055660595642472) (lf 7305658333200028598407)) (node (lf 1368103) (lf 1008885487810871312) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 16912449576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 6493920521460625080328) (lf 1990887) (lf 1990887))) (node (node (lf 9731956871) (lf 3162419) (lf 9731956871) (lf 9731956871)) (node (lf 16040468623) (lf 864774695634042904) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967695) (lf 8855392017465150701620) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846266603) (lf 7231916387398939181068) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 113254932480028) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 116561655005256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 936838893184614436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946378251) (lf 105564055535656) (lf 1946378251) (lf 1946378251)) (node (lf 173727132581916) (lf 8855256897381701435422) (lf 173727132581916) (lf 173727132581916)) (node (lf 2056415) (lf 122605076463630) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 7674674287159932289060) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1597575) (lf 141304224653533) (lf 1153049059096592422) (lf 1597575)) (node (lf 999887088878043286) (lf 12214362166) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 141300197630113) (lf 139648580960286) (lf 141300197630113) (lf 141300197630113)) (node (lf 16980386013) (lf 1004399484933111844) (lf 16980386013) (lf 16980386013))) (node (node (lf 900799099506311300) (lf 3490065) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339370061861) (lf 1135001673762045968) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 12886310976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6778560549) (lf 6494001586253917896712) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605750792) (lf 3473729) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879686289) (lf 10200875032) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 7822347328837284118582) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 140747018321934) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 3228021) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730988573316399126) (lf 12214255644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 974871) (lf 116562057658446) (lf 974871) (lf 974871)) (node (lf 141303419314385) (lf 96767761170480) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 4630683653) (lf 141304358985975) (lf 8707800048277673082928) (lf 4630683653)) (node (lf 1008911880453079192) (lf 927853686511222860) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042086981) (lf 1144013269854748712) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 936845485086998576) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7453250302387237781643) (lf 3522845) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417387) (lf 7600923328666862616592) (lf 1417387) (lf 1417387)) (node (lf 100344827939109294114947140) (lf 1080980470345105492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927719) (lf 9002893888271801679880) (lf 7449927719) (lf 7449927719))) (node (node (lf 114909770817673) (lf 3457357) (lf 114909770817673) (lf 114909770817673)) (node (lf 12282405043) (lf 7822284261949826400280) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595473) (lf 8855337980866691924032) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826572574823) (lf 6789140490831622602772) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1253401) (lf 1597475) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 15033171996) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 139652204838996) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 17181179966) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4764803079) (lf 141303419248833) (lf 1153035866164822072) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 774702708455309328) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 13690830888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 720652915320127496) (lf 942181) (lf 942181))) (node (node (lf 918828891648401546) (lf 3309863) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739076749) (lf 8855364976076177129488) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 9297978767246163886132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080992019110461640) (lf 7674512144379207122956) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 3473751) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 131951596797976) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855446076609772716176) (lf 123158187999296) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040943823) (lf 8560117993903508357140) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715631349897) (lf 286748) (lf 101715631349897) (lf 101715631349897)) (node (lf 12013887643) (lf 11544018974) (lf 12013887643) (lf 12013887643)) (node (lf 680011) (lf 936823495659749384) (lf 680011) (lf 680011)) (node (lf 1135041812513980628) (lf 6789149506826970382372) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 22541666230281) (lf 22541666230281)) (node (lf 10847144912192639614982) (lf 774706006990241808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 918833291573428276) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 747685508200841224) (lf 1925315) (lf 1925315))) (node (node (lf 10671480971) (lf 3309875) (lf 10671480971) (lf 10671480971)) (node (lf 16040386703) (lf 954846689523630104) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 123157382692916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 1153018271025725452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840614172431630340) (lf 3228003) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 138546786926620) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 123158724870216) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510795824) (lf 140748495519780) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671579275) (lf 1597480) (lf 10671579275) (lf 10671579275)) (node (lf 1423205656265392156) (lf 8855301933377975222302) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 2056395) (lf 140752454844436) (lf 2056395) (lf 2056395)) (node (lf 8523833459) (lf 1153022670682914852) (lf 8523833459) (lf 8523833459)))))))
set_option maxRecDepth 524288 in
private def p38337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c43568ec505da3a9c37782bd11c621bc4ce88190f9d44de88982cd22123af48998ec9049e44dc02682710d5a3b1473c85710d3600fc21788190f9e268443b892d088a3a2425b813901b944de8898e79059a0ce48868eb31cca103c176912f1d4d44ce8898e79059a4434759824f0d6209c4137804d06ee3994758820902ae0e3c2078335226623da89ac2ed1d4d44a60ab833486730b347518eb922523a9c8868eb3081e0e4c12491131cf20ce4732820905e20bbc7638e6d0d7e018413f88d7226721bc48583f686730b3419c8ec922631ac4892c24f224944a6166910d1d663ae42078ea306723b243588249222639e41279129225f082405483f7056a44b6893890aa257093c13851299cca44960268270a2371e6c76543399d460b348868eb306720e4c75c498588620154359845e903f129c27746d988620154359846086733a8c8898e79059a443475991091d7a10bc34d803f0ae20ce476186bb0536207c3e788152236235c4378927130a111436c84b70ed61c1c39a8ec4a2373acc14d86bb115b092413d487b82fe21ec456481f85361aec124899d10de235c13d4339a2260b34884824f0d4e09c402683390f97399473c82090f963af219cc2cd22123af48898e790ae21a9c19c8eb1049e09bc138804d1cca08248928ecb0d361f046ee881f1d4e02a488d84b70e6619d43705127934e238a40fc6fb0e62207c19f8589173944967328ebd0f2e1f2e76284df097a2e2219cc249222639e4166910d1d66055c3d98391067223dc437899d22123af434d85710f95444e166824f00a2444c76291238d5a09c2890c8d9223f26a447c5113859a4434759911306a20dd41c08eb11d92206412687b30d2a1f244ce886f11ee447619b9117871e3ae2889c051059a2236127826c89cb04e474444df89ca17bc26f42cd849e0b6c16c82cd1d8a39947539113222e3af43598273222e3af435982db1d8a0b6473282cd1d4e444c05486ef06a2447473c911f1d620ddc76486951d92206473c80a90dde092c8878037041210c4446899d019612dc231856f0f9d447e01b8209086202a412581570576238c437888d114e032c0c084b70ade118a88ec3510dde092c1ba83811d623b2434a88190f660aec471886f133a1f2288bc2d91cca0b3475380a905b63b14377824b0d2e12f401d91170576238c437888d130e032c3868209103239e41c08ec8a23700ec217837506ee39e476482090ae2032c22288912233268c495511785b2399416d8ec5097a1a5c1668ea7222602a4377824b049e09cc3588ec910321c3488ad10f130d444e05486ef049600b402a80511d7a39e425e820901962234887c86f11c60aea886c24f22123af4886802d009a01447328e79221e09bc1a8836f06fa3ac4764824d02ae1ecc2b882092223060488588a6a21f014473c804d1cca00b400a842f049e19bc34586a70d5a1ac41358ec31d8a3b2425e8571088a249c495886f10ea235c4be8891221e3a9c05482090195443e17882ef05da3b1c7368ea30dda1ae403082490cd209fc3d9838d069e3ac2886d1091d7a093c136827106a20dec1b7837d0d161ab473c8eb11d923b140ab8571049a1ecc40c87cd133a442e43788f70675442612780550d6609c2883c989220b268c46851038d3200f41314c259d460a5c6125101911a249c065817b088925fe43a897f0cd143fe732830d1cda05240878a968e73186c2e686528e6b1cd43368738a1fb092c030827ca1f7225c87cc9b3118143de36186dea1e71aac4114adf8f720ddc3f24ad79d320da473c4acd959a43cc56b851b0a0a2b7a566d0f715ae2b4c2848acca1ef43dc6b5850b1ae143de29185171acd43d65558ae30f8e2bb2879c5290a3a14446c450f195562ce40408ce695af2b5c56d850f159543be1b5836d1e8543b602e86bb04f93afe2178041088a110475f847d0ae239e275fcec908fa3afa875cc2b0dae3292874c0bd0c09439e3dc86a30fbd438e8718c06a1cb18c42e9854f0ca5438e5eb86d718351ba63cf86e78dd219ac37350e18c62159c2e685bca1bf0a5c1458e9aa1bb18c429784ab09f5436e31990b4a1b302d416780daa1af124c24785bca1ab0fac869c81310221a22868d09f044a128e0ff802a893b128c2d3849ca19f10c42bf86af08c543362eb81eaa197175c0f650c992e2431e4d7895092a7184c2ba820b12a643164d288bca1871834105863d218322ec4d78970a17f129c260494b89661402440c881129516662cf8599106d42f6319846b095614b427d50bb901242e615f83e8a16f18c429a90b588d613fa859c46b0c6214d427d50b1901e211a857c6310a82187432850ad901220aa855c4ab09b542a631a87f5101e212c17e83e8a14f3a7c754829b1d5942960e390a3918226cc45743e5906e07be4648979137507960f785ab03c90f8e1f2860307c542863778708a13f06cc0fe8224a13b1a8c36f509b8e2a1c9c3445099862a148c062811ca12f18bc0f9908ea12b1c5c3948688a127080410f5091942e284c344508f8802421a846c3d503d1422e31485c10c0e18fa844d08b211234341dd8ce2a1172d0459d83b7167142261e283bf19b9421e0d48210a10b3b1c76287711d55420e314852b0b92190a840c5c90c7502de05980b70c0941fe12582b6a0fb057c1a7507b848e097a83cc04b01b9) (ReplayFast.packedGroup 6 0x45341398ebd0d4e15c47618779185900fe4778ec90f9e3b1440c86950d1e39e41c88eb3184a0294755824f104a3ac41b7914d04da09cc75e86a70ae200fc8a38ec30f9a12f43bc899f1cca21d4169898921423a9a412c68f1cf230941268157221623bc76487cf1d8a206434a868f1cf230944c3899d0f9a15bc2b88ebd08621acc23184b721ed1f3e3478e7907223acc4778ec9184a093c356827104e60b541b78ea71d62092c3d981570676443447d89a311cd1a3e1c88eb311de3b2461280a5049e0dec13986a70d5a3b0c76288190d1e1eb468383911d660dec42d870fa27a0f72347cec5014a3aac3bc83911d660dec6128d028cc320942f8882c872323bc7648c25014a3aac20a91151cca1c3c35687cf0cba197c330868f0d363b0c75e9109229a0b5475380a90572239c43a88fb10ee39e41ba8eb1066e3b2c1c88793223921de7328c25225d1f3e3878c25014a3aac765887718463b0c3c98ddd014a3aac61288ef1d9221dc0288e7900aa3af42b88c231d86445473282090f9e205438786ad18520a4c88ec8931d4530a60288055184e09945b84c27984e1cd4310858898470ab461d8265185521de4778ec90e1e1ab4612824f184609cc16a8ea7049621dc1ba8eb10f664434473887511f64472449c6c90dc121de88a8e650e1e308c16a8ea7049602947558415184a44bc73c407180e216f2437c0a90496242c487886f10ee238c44982b901961bac37984b71d8e1e1c39747cf8e1e1ab488a8e65014a3aac20a88ef1d9230941278c290f9e308c13982d506ea3a9c73c824b0152082401b83ff12162434487886f10ea21dc471899f11260ae40658667096e1f342b785711d7a30f621884628f9f445473280a51d5610544778ec9184a01540288ebd1cf208242b887ce98531c3c35683b511de093c7588c29184609bc02883869853093438780a51d56105461282d5187a3a9a3e5c0750b791c3e387914d00aa10c40528eab082a23bc7648ec510321f2c6148695222a39946129135096e118c2b7914506ea3ac43d987cd133e21d448683f8a28b15bc76488190d2a39e410487cf87fe1f3c48651358e1e45340528eab082a23bc7648ec510321f2c6148695222a399461291351d620dd473c820907fe243c43b898b228944d60528eab082a23bc7648ec510321f2c6148695184a1ecc87b898910ea267c3e450f791de3b2476288190d2a02948a28eaa8e1f0294755841511de3b2476288190f9630a434a91151cca3af4217803b097a452c2208479226a21dc4c5870f0ed61de484290f71d8544d675e91151cca3b144778ec90d2a0294755841510321f2c6148c25226a39e4127805104e60dd475887b313421f228a5c8ef1d923b1440c8695014a3aac4958875131245168a2870ea28f10bc22287cd125a45064c889a0a26b12f401d842f10321a54104857107fe111488c890c8f9744548848c2300a21f2a88ac0a51d5610544778ec9184a013461182d305be3a9c762824b103230f68868c2fa25a0fe2616c70913121f3e43a899f0f9d30a67628c25014a3aac35382671d861de41568c39185e445461e4c23814a3aac20a88ef1d92093c13886a70d5a3b0c7628779055a20646148c23185a445642d87ac931b1bbc125898c91df23bc15f9114a22f26a447851158d6230940528eab049e09bc138838106fa0ddc0268e791d663ac47328209082a09341fb890b10de23dc88b912891df1ac461280a51d56093c753824b11de09bc138838106fa013473c8eb3226a3992477cea704961ac461280a51d56093c88a8ec5228e1bbc173804d221a09cc47188e707020df41bb886f10ea39e47598eb111de261c47d8157082a0c6c894833b0632042c1c683910cbe0ab4751870b1d8612dc36480dd00360a2288ac2df1cca3a9c1258c25014a3aac88a838106fa39e47599135882a44ba88ac2df1cca3a9c12586b1184a0294755824f04e6014473c912f2203104475c4c25984a44024c6c0a9097a4454385487f90fe2632887c9a711ad30961258ea706a2093c61286ad05aa09ba612c2bf184944061a8824f22021ab413980511cf20db41ad8ec9226a3ac2880c351229a3af4217824f1d8a450476486952296309415f8ea7229e09cc016804d00a2399473c80a9097a443c880514fa2823b2461282bf1d4e3b1434a80a51d561a9c7618779103242844c3886f11c644328a6c24f00aa1acc13950ff8d2a10bc01d84bd088a1f1c3864c259d8a0d440528eab049e4424137826d1d7a1a9c0268ec31cca137c3bc84bd195643fc61282ff0f4d452e7628351014a3aac12786ed0dde3b1c75382bf221209b475e804d1cca137c17e84bd21fd45067628351014a093c358826f04e600b4026805500a2399475e8e79228e45043779149857e3a9a8a3cec51d5645163b58779210a3b0c8a1c6c30dc145067628697097a10bc358870b131221d449584450ade0d6c56f8eb0a27f19a443f8982a27b075c744513b8dde0ada37cc72f0dee1be4302513991ae269c47742878d1200ac143868900561fdc0dd83b0a26f1ee43f051358f721f84889c81d1d95443616682b71cca1bbc16f8ec4859b02a415a40a5859a443475991131cf20d8c052513391b20ce64d488e4814b3ae419c80a5049644d2052d1131cf20b3419c91091d7a44cc76485710d36093c89b8013014a)) (q (ReplayFast.packedGroup 6 0x5fc0be856f04121f8c7448e65102a436609c90d901ba3a9c25b911ca2ab0a447515153815a3b1c17b8e6c985b0f743f087e50c4630b28a8c1d707b9453e0258192a297106c7654c2d8ba230b42c151478f423b2a86bc03f1d32091c6ee8de108c2435c76186bb052209ea8a2c2ef1d8e39b435f913580c209fa897c2b7056a198c004827ea23b1bbc38651158d8a1a22384c76d0e1121c601f8e990d3a1dac3c8879b10e121d6237802a90e33b1c76288190e11123e755803f1d32123c1458ea3074209541518ec30d920a240378e6d00e601d400f801d048e37746f08871069e0d441b883731cf23b2401e869d21423a9c13182cb11a21a244d186a1121a21d476250a1848e02b415a88e71346234413148718cde1eec1a385bd07b2175c372448f891e21c4755848f05f63b1c75c90a10ed642143b98ec311271a844495111815a124a886c4cb1d9521c67538871119a269c4718c27015a39b417f910b9d8e4406379907ea14321c420888cf222e0c62613c03f09263a62247c48f134e2334438498d82be0662438c03f1d32091c3818ec906e621c4762869904ba097c56b802d0082057c8508ebc90e309543dc887106e600fc74c82471bba3784354815304b6097c56b869f0d2641f475e8ec3074a10c4029857f21ae11820a9c6a9007e3a640168041007a00e475e8e791cca10c42bf81528e07091c34e836b04b9123e7518eab091e1c0c1a8837106e62632384c6ed0e11263601f8e99048e3aac73c803d04b623444d1890d119e26a44788ec91d46377443a8ddb1d8a3a9c37d898d1d721aac2088ebd06320fdc1fc85710ed6082440a8e6505ae309a247c8e311ae00fc74c8247071a123c13c86630d7e00240308ec71cda0ae417e8ea68e073a8c75582550e060d3c337867d0f723b2401f8e990d3a091c6ed8ea71d7210441b5825d119e23444d489a311e2243418c887507f21dac76288151bbf0afc3984ddb91c6235c15b82b50cc6002413e498d9d72104418c83f707f21dac10488150e620b5c73248759d72104440c83f88e07238c7558021002a057c381887492d73af4052846290eb00fc74c8e79007a091c15b8ea71d722b5c208825b119e23444d489a311e2243418b83f70216082473282bf01b51c0e01f8e9902be39e401e80150042238c46b8ea31d56091c32e866304fa00242498ea71d722b5c2088261119e23444d489a311e2243418c831707ee0fe408582091cca1c0c06d82d71d89124e12382b4891f00fc74c8247071a0e84751828b04f50ace054803f1d32091c15a88cd007e3a6401c8eb9048e37746f088e710ea23ec4b58ea30566098c12d865f0d161a6434e86930d3e0a2c1468ec51d923b0c75e8eab1d661e5c37386e1091e124c33b867b0d8a16f44388eb1072e0cda438c373074605841a742b391ce21d447d896b1d46239443888d9119a0acc01f8e990072030475c898d05d1077635283d507ba0e8c1d281dd185b435c2de86c70dc926361a8803f1d32091c4c68ec9185a41ec32d827b071a0e5c75882550f7241f456b4c2d8d520d4401f8e991bba3784145828d05223aac7598ec30f2e2b5c37086e706b219dc33d86c70d8a3ac483e87e5074630962e785bc931b00fc1b58e9892d72334159803f1d3200e4060825112d63b0c3648c251d6230a41a88ddb185a3af44c68ec51bbe1a843dc90ff0e461f8287fc6a10dc12636217803f1d3200e44c389270dde263425e90ff0ed611047648479213930b601f8c2d05d143de02990a18afe0662616c6c904a200fc74c8c2d1bbf0dac7644c2d8d4a10c41a887b91859376e1a8803f1d321a2c34c869d0d3e3b147648ebd0f7210c4616d0950fc130a63648251007e3a6412382630d161a6434e869f1d8a3b2475e87b908621a2438986e0984b25ac76186c904a2233401f8e990072091c61182630cbe1a2c34c869d0d3e0cdc19d8ec51d923af41c68157051239e400890cf0e4a1b82611c03f06b23a624cfc6990e1125ae466803f1d3200e4123869320f6098c15388b71d6524ae03a828891df014c86748b786a2094401f8e9915ae0d641b58eb11d920e843dc907c911f0bfc7364883840a080c015487780120ae2437c9a9111d21b640c8ec8905b1d7c34448258de63b1a3e7c86d001d1de61ff8ea28d2b080c1f3468f8f723b2226ac6ad0e61132e20e8e88897705f41fb81bf081a0f5a1ffc249072609ec13c86bf00c23b1c17e8e6c87231e4c76541558862054e26b8462814b13542658604807f23bc7648391007e00b4026805500a2399475e8e7902a6206476286ad11de3b241c8803f005a013473280551d7a014473c81531d962064762881504123acc61280a51d56093c0aa87b31d623ae41b7841104de0b541fb886f1d4d055601f80511cf223bc76480551d7a15c40268e65041200b41c88eb3184a05541b78eb1049a055c888415591de3b241c8803f005a013473280551d7a014473c81531d9620647628815041230940528eab049e09bc16a8ea710de055475c4183934e23da0aac41107ed054e1048c25014a3aac6ef8ddb02a644041ff41538ae21a6c217890d10ea22a4495899f0302060c22184450f9a054c0aa85cb097612e43d885eb12d609b60e38883116d00fe4778ec90f9e3b1440c86950d1e39e41c88eb3184a0294755824f007e199c3d98eb106de) (q (ReplayFast.packedGroup 6 0x269c46b80a51d663ae414f877908c63a9c17d803f1d32051c75584631d4e038c46789a911e202947598eb908260a7c18c876b06c223444d1890d07f2205476390850ee61bec76186a11bbd118e0528eb3028e3aac01f8e99053e091c23180e3119a269c4718ddb056a3a8c056888e88c700fc74c82471d8e1bcc15b88e713462344071c0a51d6600fc74c81471d560a7c1b082ba81bf037c00980e2869b0bb426c8ea6828f0b3c75c8147014a3acc2078c9e859f3a2420f8eca82ff1e5c4494147814a3acc01f8e99048e0d840bf8ea705a20b3c76281471cc90ace35787e082ff0294759817f069a3a8a0bfc0a51d6600fc74c8361048e118c1538ec305e639b475c80ad081e0ad447388e31346269c468890b056605fc1fc8e65008200f440a82dd1d7a39e476286a510323b243dc83790fc1118e0528eb3007e3a641b082bb119a269c47182f522150ffe37981dc857700fc74c824705750f86030824707c209f432d866304ba05f40ee43e1848e235c46c89a713522334472825d0cba07721a6c03f1d320a341238eb907260d8427289a7119a0aee12e870304b61a6476481531d890ae64c8890e83bb02b415c417f814a3acc01f8e99048e098c12d8693051a3b0c6148ea282a3186c2c241478d3200e413188cd134e235c065c03f1d320bb47518eb9051a0ffa052c48f2296032c1d08ea306960e941d1833f071a123c05281511d4e00fc74c8247028e23344d388d705e245120a3c03f1d3239e401e8ad7048e37746f0814682a300fc74c8e79007a2b5c1238ddd1bc213944d388cd028f098c0bf869d1d86054476440a581960e84751838d091e00fc74c8247069a029416882dd1d4e399427289a7056502966f08ddd091e0d340a38ebd014a3a9c06583a11d460cfc1c6803f1d32091c27289a7119a0aec0bf81dd1d850aee01f8e990072399426b82ba814b014c355843107be0f8437d80a50e6e118c86787330c461e6c4134147869a032c1d08ea306960cfc1c6848f007e3a6412384370d3e01040a38ea7097623344d384e591ae238c89744bb807e3a64123826302fe0dac7618ec90f2e1a8425d44d9807e3a6412388a8828f032c1a6833f091e0bbc88d833109ca45440a3434d81960e847518349074a0e8c19f838d091e095401f8e99048e3b1434c84d9119a23444d389a311ae238c4c4834d225e399475383e10dde15ec75e84df097a327463f82f107e23b1c376870c8af70e34218857d059215ea2bec03f1d323b142bf857d1d9220ac1b5881919111bbe01f8e99048e032c1c68ec509b223344d388e307423a8c46b912f22911a3e331827e8af700fc74c824700a600ac02c90d704fe1a9435d8ec289b300fc74c80cb06920cfc26c8039069a399226cc03f1d321a64065834b067e123c1238ddd1bc2098c0bf836b1d863b2435181dd228e12ee3f286e10dce15ec363849a869b012c89e81928577012c1a641518d4630b2065c03f1d320aec732803901963b140a882611d921a7412a824709b2206413188d111a6268c4c8890d13420ff4104868f1cf215bc1b8907d0f5e1f3215dc0cb1d8a00fc74c815104c23b2434e848f048e1bdc1678ea709b212ec0658ec5091e1bdc1678ea70dde05441308ec91032136401f8e99048e000c01e82bb1cf2238c1b889a712160fe420683d48def032c762815104c23b2412a803f1d321bdc0168041007a3af473c843106e241f433787bd09b22064644882b0c4a188c23146f782a213640658ec5007e3a640a882611d921a74247824704c623444d18989121a20641fc840d1d963a244388139066112ee37784bb04c505f689388cc819700fc74c815104c23b2434e848f048e05f4065820507be3a9c26c86f704c623344d388e3115344048a982b48def00fc74c802d008200e475e8e6509ae0b74070426184aa0dcc3dc834e82fb05442478255007e3a6412386f70f7a0f84404834f1d4e0d441b883731cf23b2401e869d04c6233446a89a712da238c49791011d8e1e240be82dd1cca22a415a417d807e3a64764869d0e621cd435586a1096e3af475f8ec281970544247803f1d3237746f08261096e02940be8ebd1cca1a7c02088a9019600fc74c80410d3e10bc0a8824709b21a3c131856f11aa11144b6892e819700fc74c8247019622444d188d109b2098a454c0a9014e3a9c1778e6c8d1f082473c8e8906e2075c0cb4261891e098416883e889b3095401f8e9906a20dac347834e84c30fa437d8151091e095401f8e99048e0bb417882ef1d463b1c73686bf00c2446c399866f0d161aac350834f1d7a3b0c1a880410522098413e84cda21e233225dc8cd134e238c15b417f807e3a64349824702fd0d3627280e282ff098c12f88b722a905f626684d90c09054601f8e9902be39e401e834d068a058c0a88029002a008424782471bba378456b817d1d8a05fc25d8ec90d521f8440a880907fa24344d188d11152098c0c0869f0ade25aa25dc03f1d3200f4123869d04c6234446989a31322243445584baa1b311b4250417f84123a24732813905ba036a0bec15f007e2b5c73c80150042123c74c82470d32440c46889a3131224340be8ec910320ff41048e8921b239920bec15f007e2b5c73c834d068a054400a8021091e05f40df83d882fb00fc74c82472206234c4c888ab11a2268c4c48699007a) (ReplayFast.packedGroup 6 0x8442cf8836863303a408f42cf92f2232215dc9af11750ade460827f9366246213dc1b10fea0eba12fc8c1136622e20a9c1ad2125038e3188738819718842238582807f1b4c36885bc8017203c3fa8844800b0944369892a800300047558eb9014a3ac401f8e99048e054c0058ea3000a3b0c15182bb119a233c4d389a911c623dc47880cb067600342498ea705f63b1c3b984110631032e0a980011d5600fc74c80051d860a8c15d88d11346262446789a911e223344d3898f11ee238c0058ea31d72029475882470cce199415b8ea705f63b1c3b987490632100c89482cf1cf100160a9803f1d32091c13d80050d161a9413180411d7900160008eab01c6054c13d82bb0626097c7598eb908220294758803f1d3209fc73c831b0196001440a83f91216243c4d3899111c6262c1674005814a3ac401f8e99048e0e4419d800504c61a7c34e8ebd1d920dfc19e4391814a3ac43d787b31d920dfc3f040cb848e197433380ca8637000475580e302a609ec15d831300163a8c085803f1d32091c47e8991131623a4167865d04c600b40018039184e399475380b501b60bec16b8ec70dda3b12167c15300163a8c071810b00023aac01f8e99048e0adc75382f91cda043c732804b016a036c06e82d7096e3b1434c870a84ff054c13d800b1d461b2401f8e99048e440c76283910dc109ee0a9800b1d463ae40008eab08221b2412880e302160294758803f1d32091c46688d1134e268c47188f7121a0fdc1fc827b04fe39e40ab820922520cec732838d0f5e199c14482b70022006c00f8ea701b60b0c344427f9d96054c75c80011d56104446889a3121a0fe413d881500163a8c12f8eb30d92378437087931d8a2064764837f09960b3a13dc6a10d4621b4762425f9d720004755841102a60294758803f1d320e3c14f82bb119e26a448483ca84b325e445a40e380023aac75c841101c5002e0008eab007e3a6414580a51d623ae41cb8247057623344d388d711ee09e4005833482ff16e424d414783062332071c0011d563ae40528eb1007e3a6412380e31cda051c75182ff05f23b1c75386f3056e23944d488f1062e0c6c151876b04f5051e1cb828b062e23cc4d18259028d038e0008eab1d720294758803f1d32091c0718ea3072e0a2c0308317227209e2071c17f01c63acc765827f134622dc12f433d8d5e15fc3f342cf8d460f541ee86e10fce1f841d481d70f161ce43db884b10c909fe0008eab007e3a6447388f322220c5c18d8ea705461dac17d827b9d86224c842425f80023aac0528eb1007e3a6412388d111f60aec1518ec30d9209ec0528eb1007e3a6435186e10f263b1434c825f071a0d32071c0011d560294758803f1d320d5414f831701c60aea13dcec90d3a1ecc065417f80023aac01f8e9902a605fc47989a311a20aec14f910d1d6505fe0a980011d5600fc74c831706360a2c151876b1d463b0c36486e10d161a8435290851d7a0bec02090a11d4d054e0528c231d61001e35186e08003029475880011d921ecc01f8e990d3a0d7c12381531d4e05fc75182f3000e39b405682bd11ce268c46888fb0197032c19d417f82a63a9c0528eb100023b243d9803f1d320d7c75c8247072e0cdc47e899111ba23a40bf8e6d05ee3b1c37986bf082505fe05680610d1e0af20a9c0a51d62000476487b3007e3a641af8eb9048e0bbc17682f11cda3a8c763839700c21afc19b912104fd000601f8e9902a6000434586990d263b14761879702fe0b4437d91130e6105fe0a980011d720294758803f1d323a9c0bf8e6d05e63a8c26c839711ce268c12cc65f0cb6091c46d88fb04f6096419b417f859e00fc74c815300021a4c76186991d8a03940bf830a859f054c000865b1d720294758803f1d32091c17882f505ee3a9c7518e6d072e0184056827f22660af20a9ceb9014a3ac401f8e99048e198c0038ea3072e054c76382f105ee3a9c736806104fe23644d488e509b1054e01f8e99048e001c7518663014a3ac475c83970de63a9c1778e6d00c209fc46c89a911f2199c1ac8336800f0bb417a88251d4d000675c80a51d6200fc74c824700021adc003838d072e0e3c7518eb305da0bd41798ea71d8e39b435c80ad1d860af435188e702fe1b844d18ec5064a234412f40078d6e001c76382f51d461aec76186a30f1a1b82003c665014a3ac401f8e99048e1afc75182ed05e63a9c73680ad057a239c4d188fb067a0cdc167815706a20d5473c870f1d65000675c80a51d6200fc74c824702a63b140008983122e238447680071d4e0bbc1768e6d1d4601841cb827e8003054c762803f1d3200044d488cf11ca23e40038ea7014a3ac475c82ed1d460e5c01f8e9906b20d361238335019700141314007848e44ea000cecb11b2001c76187a10d463ae40528eb1007e3a6412386e10d923a8c1cb827f00020d32003c8d902a63b1401f8e99048e032c759834d000e010401e86691d7a39e43d786af06fe15fc3f240cb814a3ac401f8e99048e0d5406582a71d4e44ec0be825c824f049c06d415382a60d360528eb1007e3a641ac8eb9048e098c46689a711ae238c15b834d1d4e3a8c1778397226a39b2209c87704fd097e01f8e99048e0f541a8837f220639e20a3c24711a2236c12f800104f1038e88b88ce814b00fc74c81471d56118c75380e3119a)))) (q (q (ReplayFast.packedGroup 6 0x5328bcca93018a323a843c62f080e421a8b1c6350015424e2b081670aed1c3e2eb8099029e053405880e1009e012c24d85b903cd072638781c917bd2c9e07e90b294bf031477f48a1924a22824a1c9b31285072664f8201185607241de83c3192e38dc64341c9993e080430f88091856054c849822f14be456471b83dd0206041c54e830f0392193c42c8331205a45e428b8b2722c632028bccc2b165a32148b1c07f02e23aa47aa804501350726615917903920cc271bc8090e9d297e30f863118560f6c52f830f22c6193c4278859066238dc815902d0c0a45ec2018ccf0a2e148c65d84ab196145ee64a85170a4632442558c8ea2c7297c1ed917922c60cc28bccc2b061e40c28b1cc2b0c3e072676280a103923ada52fc3db18562a4c52f833115360c44818902b109e100c5504a5f94be187c3188c2b10b2458c7628aa101422a5420180851d75424e100861f0c6230ac2bd909304420f6c2d5865501f621641988f9d164b0c441878a9a839301fc0418b24838307242c781c0a2ef216476241538c6208ac0a951758c6a458a8b9c8fd123945c628a860d0c52129c8b78897113a26cc4cc894312ea13bc2c5863c9177159c45d516f818a142c08e40cb8ace032a8b1c84d0eae211a4cbc999132d262e0d1890e8e1f1c3c4c58bdea18b0cfc8b1498b931633122c0c44d0b01262e64f90c5185618a464b83bd22de2cbc0d191670b5616c4487816702e205cc643898b198145be4048a0d04020f9c12a860d0c520fa431a8c2b035a054c112822701ca02ec54e830f0596040c08382fd196e235c85885151d922134320916b199625ec1a2892500562284135818b023a047c84c80c100f232b422bc45700ad1c3e3878cd2a2db06e48b3470f993e2f7c404820107ce1c3c19f916b87de321a387ccc5101208041f383330e1e30aa8b3c20112ef18dc849897704491c3e306862d192e0ef420187ed22ce2cbc0d1870f09b1459e1008637035a054c112822701ca041c54e9167196d240648089b322d3246420b4e998b8a3a626edc5670c46376a853d00f0562429a8b3c7ed0c5a1454320896f136624044a189b1073220dc2ce85e509dd45960d1839b053a071a8b1c3cf04f545862b38ddaa18b0804854d0a922b10f9631683e49167185c06288b3218a082a8afc7c1104d45768ad83870faa1f74344515b8322062401551598c6e06e41008224a2af16e42db83aea2ab188c4155153818a082a8a8c85b22970c9421151478fea18d48a35149895618128a3c00b101e212c8a2c75710d544f60d883cf07560ebc2d490d7050207ac0c5802a8def18a430587fd0ded44e646089b1042217a441b51358c62215c005512f87c60eb617683ab875616ec1d651218c2605cc0cf839087cb0f94108511b8fea3aaa88bc1b10ba207a2755c63510a23aaa889c3d1084944462f885f307cd15ee31b857a856f084415b841684e309c419f8047070509c619f838707061f64138510d8132432a885c63110be39b286bc093011a00aa867c9b3120142163ae8ec89f67119c4acc9b312b21682764c7ef0fe61a22763c5e90cb916162e885849d8b18c42a685d30ca13afe1ac8f70924724944914ebd93723ae64cc89489d671c1c06284c49d57200c4224ea78102071a751c7db0c46209a74cc17303893a260628eec91f318bc20388f89cf30314775498b8fb6262a37bc8370dee18fa736c5530cad378642e8ddc9bbf213c6eec61f0ca9376e0c785848afb434c2be463b8b8e149431d4c9d8ad618122bec3e707d20d2c2be4c2d816e00aa614c53f09fd309e3fe865c984718742a3865095af16740e149ad8102070a4d0c74309e5264621c8fc091f31ff447c9086931f171c293863c9317188c2c2498381fa42f226cc60d09b125de07d824490e3246449089b312f223044bb8871042125ae2f98603105505462b3815092a313640cf897b0422232e49288ca926b18742a48652925f180c413492b8732240e4d28902921f18342e484d912130714483c97311fb2694459431b93660c6a47cc1ef0cb923de30f88f39012209a478c33307cd239648c8921136625e446089770422177431f427f84fe26c2471c6372125238631b815291bb18d410f860310891d263a488c090172034405868891b715ac40587be8dc71a8437148d78c6a203c42548d18ace18842c248cf8ace161245dc4470b0122de7d984151f3d22d62b38580915725e44bb48a9857622c2449d0a30389028e31a87571091028605080110145223e31a884490ef187c41348718b1e18fa436c75d0ec61a22412c081090d1f3617d83e28f5f1d5c421478d867e0f8a3bcc0e5215213cc0f8859d041d1d3e19f83e68e971d2c3a786888e7318b439c4749936625ba18dc62d06351ce631f896f13660c6e46089b1063507fe0ff80f104390e462e2856107211c3e4bd83990e17249448347038ffa422c32e86f792de1bbe4d989b0879715843e083ca8da70cfc1d746b7821a082a347c6250e4220a2333c62d0fda100c41b441382f6104a332c96f2115197e0e383630385197631687ed080e20da32dc2830afb0b2c344457b8372424a272c283076513662e4863e899711ac25044bb935e26b2249c0c50102397a247c95108c726bc49a44138c260fde2b085c1079715dc1cbd0c921150e462bb81c5067b25444d788b08637) (q (ReplayFast.packedGroup 6 0x257c2d0495d92c616824adc95d0b4122964b085a09147256c2d0415b9146056a43ec8a502b5003e43e800e90e721cc007463b8c5218ea8e5c1a9042318bc108463d8b920e8e314863c82c30dcc3dc816107460d3a45dc5cf0c4222ea8e4c1ad043d20ee316883aa11f18bc84745818c46160249ac631126944e629b9138a21708e48854ddf8c6a377a6f0c6311bc10ffe12583fe95bf1ac456f50b18c6a42c24a5c633129509d6127827484e7093c139445b8862116a230c43108c11efe2b587be82cb15b40b2426f849e09ba144c2510511195e31886568cab18c432a46538c62194a328c6310ca116262b385888b07159c2c145878ace161a25ac43509691176218845ca38f02cc83c445f8862117a27dc63309f51966318865888ef10cc23b44fd8c6613f227cc63309f113fe31984fe8a0318cc280484b8c6a212a421c6351085211e31a88469d630294758434f84aa0d3a83ec25520f9088e31b8222843b18dc10e421f8c6e087a110c6370441212631a8848a33f174c8cf48db8fde236a857c5d3215d427e31b909ea38b06ac0f351c381fa43728e0c101005546fe0dc82258c6e08928dec20f0bce13ba8ddc46b0a7212828dcc4a7097d46de0d190818b9218a40e38907210146d62e491b1211546ce25584e0a36309b44bd51af8086026a8d6c13f014146ae2a2849aa35319dc37045818ace1f5c2c051a78fae1f443a551a58e223b228d1c1e903da061c86b41ff8c6e07fa8d0c1b9075d467e318861d0a82194a4c5c6290782262a611c1f311f125064bc8940908b18c4611446388ce42fc24384631279123e31a880f10891216247848489b318a426c40f181e203d4015519d867e444231fc6290c7d466e25591998c3a14bc26d5197a2120e0a88bc3cf031e445a8cac62f033e08428c9c50d231909fe13f8416a317201c4028688926f269449b515f8e36457a492c84d10061a3a45fc925117d45de30f9176925f17cc4974a95810a2a528afc7110d1144e63ac85748f5f213440187aea24718c430f88590ca937763188ddc8f5f18d43d748fb934623ea85ac18b21991ce639c858f0b1a0f9281ac0c51dcd39b60d686370be603ec10e4ddb8c6208bc7364cc38e0220a252fc5d11bb5230606084c4903f250c49945758c6e041c85a41c98ac215d20b7c0c50a423c22005c00b0392327c0b781f31856207c460884f206a334a460c81f02de0724106861f193e002c0f99123101244e466185cd0b5230ac4608631108a457c52f4cc38c62330c615513998560c446655123985640d6460840519960c4415b819f165d330e32a86510476050c2a7919294bf2ccc8908cc2903f05bc0e4820d0c3e002c42c89b11856327c460881e936318c432a86511193154c11d48c187922cba40fc16f0b9a216430f800b0392202441387c1165e4484660476f8c2609c60b98390801705bc005884f04e2334a15bc62f056d09c60b7800b10b2072464f861f03e618bc4048c2b080a207c592833104e2163c2c68211227223244d98979123226ec20b83ef1076282454e8ccb076a0ef464387431342325c19f8cb7224614d440e90350ede40ca138cc2b10b22c94202861f03e618bc54e89a104e226cc46089b1042614d40748cb684e328244048c2b1232253c20b83ef076a0ef46438c97067e06c489187c10fb633042b086130aee059c13890cc936318bc46089b10426084407280e90b3e32dc41d873b21b5268666586e7194a43ac2948fa50c9e40f240fc4050baa18c411a91870ca61ba466590eb1f79002e0b785d50392327c30f863103e6202432a8651046a002c40f8a0d1412334c1f788271052321c3ec88452162252637a8ec8903f162c2c785030c5e101410888c71332252440f833114be14d454e8ccb196e03a44d04a5f98562c948c9481f8b16140c317853b0a8e2a7465b8cad01d2207a005c16f0baa187c31886510a06195411a81c9193e07cc31788091856297c8c58b25153a334c0058c97211e23044d98897129e0fbc4138c870f821f6c66085610c2615dc104811d024203a40418cb70a6a32928c5c5030392327c0b7861f0c5e30ac762853b0a8e2a746528cb7195a0c3c0748467094e462c8b7518f926e269444d4a5f8392327c0b78c2b231e2c941989195215e037c54e8a5f1959465661591938dce329466591918dae411a8c7c4050c3e18c432881f30c5e14ec2a38a9d196e32b418780e9042643ec8b7518d88ce122a8c5c4ef2313250c44b512390560e141c380512245454e30b9152a30f08d48725181877a0c4420b517f849e0e127cdc051032905be66281c9193e18bc10688091856281c505917f19960c441f78c87230218d48c38401192e1fd419f90c510960f8c11f8b2f0ece0bf41788f9b0792067c4878cb71e1e44a40b4816f01d603b447f8879801e25b443c51878c1a07cc31788712306105c59783bd218a325a8c0c3ef190e08346698869080a460c5979181230b09047df517fa2fe334c8bac80922e945fe30681c9193e18bc1068c2b080a0fbc6439183165e45fc4b789b31182425c64b833f079e46041208a9d07c60eac18782ed1f3d460e30681f312a318bc4a8518194122834306862f22fe25bc4d988c1212e325c19f8e370406081489e517f8c7e422c2df8cc11bb71f6c6ed517d833e07122c2c5670c4616128bdc0990aa2) (ReplayFast.packedGroup 6 0x245c759844082b72ca45c8820d047a33040858b2f02b633140cf81730c2607cc317876b09b2243c4b78971076a0aec863857703920d9466884370f8205cc309820b0182158440b8c8712620cfc25284b907c644441c28cad09c61bec26a415b998a067c0b9861303e618bc8c184d9121e25bc4b8897321f20aec86388fd041e082c2bb81c90386029c01a805b19a210bc0b986130ac2205c5038c9712620e3c25c815b1851331e0f988f9080e460c66352d78a761d643d552d5a45a13ca969c757108d4b462f78650a59f0f348a852cd91fa070a965c3bb03894b2690a896ea58f01a48d752c5809230f2961c4350c094b0635887dea57f215495ec75721614aee041811ea57325ec450811ea56f181c1d147498e92422a0f7c1ef10754ad62dd82248da716ac2d486d2859f241448182cf136e3b1a71bc2011c6d3e6e19f8e37070e0e140ae8f9aa56720a43548eab1292211a958c6a90fc94abe03f8c2aa55b0bb4211512f867e44bc21152ab867e4aa640783e6a4af03a492b84f0a54f0b2c1f452a581d2046a951c0e9041d4a86199827707352cae150903096532cac59485c919792cae2e285c1165546d60d1807f23694a7e03f89b28ec340ec2b88f588eb71d843ad8688a53b1aac22f529b887205ec4a9529983e6421a94bc94309dd4a560f98210a52711dc2de51ef81d247ba4aac0e9240515ce2b98955098d25064a089ba9987257c26287fb1985497e92f820ea52311cc08290dc92ff45bc3b884c4921b25fc486509d8d464274947c6770fc14a363838f0aa183430431f528b915618fa3dbc7b70fc14a260d881eca50f11ac27c52858bca13128d2c71b23494a0e2538930a50316a42dd81e6a4ff1c842a587ac88bb013c22e527d8b7607a293dc60109c149e63578460a4ef119c89d51e98c0e170428c843923d147b68f68576a4eb118435584e0a4e70894938c0ff020600aa937c531095647d24c0c467130142ae29890aaa4db1d644b4526b8e920e8a934c34b0f7d499e2d385b903d549963f691e4a4c71acc61e50e78706439c1c552619d7225d292fc59d09dd497621b849ea4b7151424d81490896033c01552598e8613cc278859d24af179c107525588d6156a929c6ef12861ff43a188350b3613ca928c2bb0415493e4839128a49b16dc280524b9d7226e441d52498e7620d2923c04f08bd49163de907c914b18b40d187ed114a26ec41a52438eb213e2920c4ed1d7a20d291fc19f01d2070c905c8fd241548f62dd821ea36f46dc2bb4ad7891a122c2b88ad6a47718440bb87c70aed48e63fa884a930303a44c052318e0e48c291bc09d246b00740c95233936e068c4ad5231818a3c2a917c4f1245b3ae4463522ba3161812849c7c1212548a63fe8834a44f012402184dea44b17fc270922389b6013c2305221895a1a2290fd21d213620aa90ec7f106861efa90dc5e5106948662f48836a42f0b241f45215a1f21bbc763cec7210d269e2e689a6a4274804837521184020892907c0210325483633b87dea41723144a38980932b24f44ca877ea3fb101c8fe865ca41311ac27d5207900621a2902c4af09b9480e23384eea403012422e51ff80ca26bc04e4999837626628fec9bb059e08528fdc0fd09f947e607e814ca3ef067c0f9820ea3eb1d6427e51f38c1a18fc0f991f192de43e410751ef8416097e12f820ea3db431c4b8863ea3d710e40e484bf12ab24fc4aa51e98392431c4b883a2890b183c21c848503912206276877b1102266a8f3c1b3005547963fe8836a3c7180428051e18e0e1dfa8efc4391f894776357845e9ecb10e47b247e7895613e23f1c7e70cde1f8a8edc4a709dd47662f384eea1930e8c8648576a3af06cc0b251d58b1226141c551d38e0219828e8c87912c5473e3fa888ea39b213c8b151bd8eda13b28dbc33d0385229e3e788a6a34f01543598274a347200c44748439006210a8b2d1a7108544ee25384eca253183431e5103867e0eaa876c05308bd30a661480c8a1bf03ec8ac50d18e8613b2861c6a508b530a6439889093670f048db49af808a01242c149a9837601ae03585bc934f186c32849a580a2161a4d1c7c10e02206a4ccc1b50055263e1e09164930318ac8de497d8ba2468a487c629121d239631488e490e318a443849798c6e43424a9c56112a525b631490c287ef181c1fb49698c6630a2384c629131d1a36346870883bb09240ee4967852a437a4b2c24d22510b3614e90ec8497092c1664961849644ea123c2472205084e317821284f3092413c46438c52190a19bc24d066d0cee126833a866b093419a427d849209f215ac24b05690af612582bc888310bc2204443885e110a222c42f08890976123825c84c7091c13144ef8c5613ba2bbc5610aed15ce2b085728c8318a432048378c5a20da10bc62f042d083e317820e842b18bc10a48398c5a20e241ac62d106920f6316883c89eb18ac27a44f38c5613ca276c62b09d913c631584f084b7091c12d48a592f2229244fc979113d21ce4d18872910f268c4434929935224a249fc999127d22764cc889c92b726944ad495f935e257a43ec9af10f924f64d7893c926326cc4b0415b9366056a48bc917126122564b68894911325b44444669934e19a23e7c9a70f9d19a64be866892c7260433445eb92d217aa4b0c9650bd5257e4b385ea8b43))) (q (ReplayFast.packedGroup 6 0x4ca61008220a39716ac2dc849e8e931d248e55327833e258a992c47301f213ea991c015069d4b86991835b25c14c8e79783691edd1a3e42d868e8def1fb437b53218f8e0fda8f6c60723d94c7e3f68398a63b15440a751d783fa475a98dc1b311c54c660cf879ca62f0afc173531586ba0e628e9c6250e5a20a24b6c5c10c26148406283a312da25c42f3893d218e13148e98576a62713dc2ad53118346243a987c04301b94c36283930b894e13c2589c3f516254c263918828872305dc1c85307857e0f8a982c5ff108d4c0e3a1883aa603080c1a751b7834646da958ceab10061fbc41392b110514bfe67c92fd87ea36f28f5ccdd07ea34d23dec7bd069d479e0db91e6a1a3146c253846721a146f628d84a7237a47aa97dc0fb04414ba630e92e8a5f3031476c52f79a6a1f1c66e52f59a061d0c67852f382e617140f98892a5e314f432b48dd90ae237291ec0fb0445237691e86550b5216ac46e523d8be617c491e888e9f6718ac7d94eb38c3a3aca977c5d30a9e1962138c613034609c2976c1f323294bae3918660a5d3152432b52e78ba6153432c52e5820e0882971c4b50c09085e96a82168ae7183c21c8572a5c30d6479443918c220e42449c1a91126472a96fc72305d509d63588274a5bb1c8c17152db833e224c8ca52cb80a630f2962c7ed16754ace2ed863e8d8f06a40d18b108d8b1b1c36285bca55f2d542e48db0a25f24f4262415b8d46056a724d12f06ba392291fc1a3038944be8978fb0a47737342038c1ca463241c31f5225887207228dbc19f17f144e605682b4a25f0d647be4e4986d63dba714c53b0cad38867148e4906d63882714c35d06b238a2787c04b05d53b7615f82e09d67151c32b4cc98ba61952663c7ed185324ac4db4b29967233740d18e98952b3b4473581151e1d255e2958640801f003c6604927a58a12623cec171121d1e0e44788470fde46943a5816f8fb2198203ec1712595003e0078b2e80f745dc30f85470e424894347400f993e01ec11882391722003c6658957193e01f476e8c9f10be327c66883f5190e0f348a5407d90be4af4669407b965e01ec03e8b91193e05bc49343cb80fe07020b7ccc502e62ca430983cb02dd066e312872109b5065e0cd8015032d05be54a822d0f060ed421186610f3a1c8406f8cad02de2a7254aceb3047a282e1978422940f30ac03f8a9493431484062896c92c705cc4874927801e332a26ad26109e501ee03e8b91001e327c4938b2f19963344594807b09aa331203dccc512c601ea493cb2f00fa2ca45c8800f193e249c66589a122c633524d0c4d522c6332226ad08b12c61352493c9271721258e1068963065e08f24b1c19f02e6243c35ec3b5084501f60078c9f00fa216c665407d993e2ca45c8800f00fa2cbc35e89a089ab13544b846bd905e21840b9862d083e184c2b08cc519a2422c3fe896f12e225cc87c82bb218e135447e81c9041a07cc0cf823d1262083c10581c3097203940608079195a07d62a5814880fb2ca45c8800f193e30a459789a1105e218403dcbdf045a18b40b986130ac22a746628c9719a2281c505908b03461fb43fe896f12e225cc3778959218e23f441a85770392070c35e87c30f8a11ec03e807b194a44e465b84e90e8a24c44b181f503ee21e2614c00f1722327c0f98c2916622cb459188f910aa2cca614cc9f1342331c64b49a199962154669400f801e33020dac803256623ca007cc9f001e08c411c8b91036a2cbc4abcbdf10ba187c54e923b0d6d06d65978c9f1722003c1188bdf185206d466883f5190e22fe1e6912e8d6f067c0f985c502e6184c8db8577129e255c87c88bf0d6e083a0dac239185205cc2e28a9d033e184c327841d083e193466883f5190e06d43e092af236d06d619f91570756282450686310ed60e141c38051032a00742b6815d036a00fc1f390d30d4e30ac04d84a1062626828f7c85719a5474e3e091d2985330a4597823117be067c2e2817310ba187c309923123de329404091b724771f0447951ef83e6174c8578651195a14d406291ef196d48c611c8a9c98532cbc1188c291dbb33445ef8c23192d30a62e28173046208e43b58cd1153a2f7c6698857101e223c2d48c290e6a037c9188cac985318748578651194a140c2978081196e119c91f400f801e330232dc7d90cb5003e5978cc5172205cc5948613211625c48638577193e30a4007923b045a4b6c76e92dd06ca321a96ec38f193d3b761168a9d211625cc47e8173038220241009159071e0fa41f38c8701760d240cb8f63083e0dac7aa8f3f022a3b7402680daa5b70ed46158cc502e6422c4b988fd03824b6603f8a9ca4772e440078c2916523acc66281730c26422c4b890c70aee1f045ef819f121e0d947cd8c869d670ed46628173121e067c5ef4c2997222cbc493ccc5192e05cc4c58c2a8f07422c4b988fd153a05cc95781c082b71a84330400f96522e440ad800f19811ae60838500801f327c0078cc5193e422c4b88cd1165e1356863923b17be321c1c7c3cd22b20cfc1d582f907c5003e6628cd1165e422c4ba899712e623f44b890c7127a25bc31486130ac205cc2bb81c917be281c5058c970f861f1411681a3153a070c295807d010201ec007896d018a045440c881708821dfc3c18931124e1bc435c8668801f179c0fa81f7001e) (q (ReplayFast.packedGroup 6 0x38242088e0ca79b0dbc1f346bf863e090202ec05d0d7d4f2e31a863110d10186030827884fb018413e46bf8d7e09f238cc7190d114f263918868a78f02c408453c583e618341054c638a2a14ac63153c383d608fa19cc27911b20ce44b052b78b824ada9e0c6310c6e09029dfc0e91881314e2fc85f7217131366298c4f0a0e31329dec06502114eee01c825aa76f4edc7268e390546388a9dcc5d50ca94ede9db8e41054e387a9dbc29f055a389a019c03320f501d603a806f09f53fc648b888a9eb74edc7ad83691fe14ede1ad83591e7d243e0b883c7121d4ed62ea823512694ea6233850d09dd4e9e28984f0a73f175411b81e8a5f708b497d5393820e45629c5c323271308cc21053678f720d3a6c4c04302464d9a6b8cd711ad614346c44d678a3e359a9c3c5090a1e35a26b3c5130a4a359a6b8c5070a3235c2915c6f50e5d04b627c8501025a157a3a8c75108e213e238ec621095614c438e845309b51256312922a80931254352804908c14a9628592a48ae7170c2b940b982ba02e401553858b8e190a9bec5130e864dec41a858d0b360e8c93084eca6f726e44dd8eb9115613b42c583a2a4971d0c86887ed24954dd62e88093031a079a958c6fb0d5a0b543994eab85a601340704b4b826604fc26e474b8e960ee41dd8b1e8e972ce41e08c3a836b214440188470eae3aac3f788510e9619849ac81b50ce2200c41486230fca189430f911b25620ed41e98b4aa563108c18e8a0c8e971d2c3129359036a19c433f93870e6617cc85d508582e6262a5a5ca21139a29345218a5513ca4e9c528478985a24d0a3a5c74b26b206d47558803086219fc33885a910a2211c5a592b10b061e249bd4b4b96961d2c9ac81b5100619fc3388851108e0f4c21187898f120c743994b4ba6b206d400c8029004a007c75585a9100621445a58ea326e92d2e428863526b206d421a8eab0b5e200c3028201104e1f0488d8b4a9d3f3a7c7fc8fe305323a6a74fce9f051a0a947524e9f9d6a0a3c80a474b8e5a1d2a5a5ca21139a29344f286c713fe0f043b74949932e25d23a5d359141a06d675587f30fde2144401884722364ea49c98427084625245a5874b210a4ebc3ab8767036a17cc30f93891d3e4e142aa938b0fb24df41ec8acd03be40f480d8967217630aa9c5c851100642149d788470eae4e4c2118427036a187c3b38eab0fde1fcc4a4874b27124e142aa8e9f16964ea488d8661212a4e2c566903d20364e0c801538ba73e4df29c2c5b70b524e129c4c6ab0d5e198274fc8512726108c21381b50c3e200c42387670eae42149d78eab0fde1fcc3a585b70b523a7c9c2c49f093204fc2ad4e9f90a24e4c2118427036a187c4019085275e3aac423894916964ea488d8e9f26fa0f640ef8e9518762a3c5be8c5f18de4e2c6354e9f90a2200c84288470eae3aac3f987ef0fb2198484a90ea9d2b3a541518297055e3a4a74ace9505520a4474f4e95a70a3a523a5c15b0e964e225a5c7f30fde4ecc33086f5212a2d2a9d9c6b106fa1f929d8c01501b9252640188510c463a8c4a453af8c4a1c9c41453ad9d163e2c1478f78a1d743ac6655393a72642149d6934312914eb642888030fb24d0c41350859d5621444019084a75710341948233001d4ea64288803108e0bd44288803108e109c21182fb268606d29d3c51f0346493a9d2c011003a06529d1d11110514e863c290fea73f1034213842307a6003a5a5c6ad169644aa9cec623001d4e6e356912aa7331a4c131825d007a00e41518edaa72f0944144801f212943262e090c8a2f345e45c25395914225ea9c9c85110060bc44235391818a04829bdceab10a2109c21181d726f54e3e2978650a71b08dc6f0426f8d6209ba9c5c17b12d94e260ad86e0a6fb109c211823307b1252675585a910a2200c42392b1105243cc4a4526b821e0464935820ea6f716a4401862326f643ce31187d721e622d29bdd37d004a4dea9c3c85110064b4a9bec62310063b243eb937d10454e1614e8fdca7070a2c615537b8b522d2c9bd8ec9003e4dd29c0c0b7266e036a9bfc8b503314df62d49345116a1aac9bdc02700523b229bcc6ad04dd4dde02581989697005c00c8ec894d3186c2e6865494c7298c290852b1695298e534851f14c54dd60c9802b0862160a9b9c4f126e317641d1536f8c120e8a9b6c6090a3e0e8a9b5c0df1dd94da60279367816203729b2c0b501b94d8e0288588a6c3082485f535f80a201542c152c9a59218fa8b2c82922ca209a126c249049a0e6a9aec9970efd4d6e644870718fd44be8978970a6b3095412983e2a6af231c75c88c50c5e03a4233895b0bbe13ba9aac7672161494646180c50c2e49429a9c5e509d94d262e6861b268e1ee483e9348a6a31ee49a7c6a90fc14d1645a9345119d06d620e81b4a69b4254414534b840208f29a4c7e10d5e160a9a3c8cf116a057c9a2c05303254d0e2f885f307d14d0615f82e283df101c0f79298a67f004406e533d818a147408d533b8aba032c2ad44b3896600aa99cc4ff09fa16e430082248197173c06553378096013c2c140f1a63603c28b2c803234a4592922c3e9248a0f8a078c0f109474c6c1118221036e128a99ac0f301ee00aa927d24f1d314cce4059331911e42168428846a65f172431f532da08a0454784523d845a48f2995c5ff09b5) (ReplayFast.packedGroup 6 0xe2419a8e2d27d20f34241841d0bd9120e62983891be60cd625e8389090601246e8841d066912f61c4848309790cd670083351c1112f67158de50542391a241c04909060f341c485ed083a38e4723448387124edc3a793ee82ab013c355815487271d4c3a686888713314c01c8c9f27ce00e46298c9f0c6a18dc2418c1f0bea120c2fc85f707d20bb4177874f064618d41c4841f27e60e4c55c43898bf217dc1f482ed05de1d3c191838918a612f43c945f5890617e42fb83e905da1d3c31986350bea349a1c9c41b0725120e2fc85f707d20bb417782f10e9e0c941918c530c661bb420384830f26107c70b879f1882382c7018299051a0a6c6e78e011bae384a3cfd3f30e862aca3c9c6331bf238d47278793277e2a1a3c9c299051a0a6c6f846ed8c6618dc37685f517e11bb631b85f51cba2fda2fac483097a0e4e20f8e0b0726380a25ece4f072638d2241c41b0713106470d40498072314c64f403980921bb470d93d1007210346298e0f097a44c420680490dda4f4470d80391bb2383c70884bd0b6a16942418deb0bea07a41bc83888ddb103431886370482314c01c81331bd201249e9840d185637443468dec859b095412983ea849309241664049809200e420686310c6e221c3768049007210346298793026a0cc46f18e011c06386c3d08e13052230aa3c9c6ed0072314c6ec8e031b9e4fac14e868d1c251bb602485f90bee0bb41f445f5826a4b1a19ac2a11b9d01260248de31bb210341c48373067e0f6c19a81df0bdb4ff47044335881a17dc2f683350d9217d441393f48beb17dc31a86310bda21946ea882a866b0cd472043898bf217dc1f340498072314c0248043009a04be9f48c2a8093314c6158039081a0d442fc85f70bea18d431885ed1bea21a4432881500160e249ef87930f3e0ff4415891106e61f6c43f83eb0dda02d46e98049025d0e261b7837b06fa0e22376c76b27be387c9fd87931c8a390c376899e9beb314c6158df39c6a391c1458295052e37c67158de51bae396a1c4cc530bee17b441583890e3644aa6f6d3b7009a44ac35686b1097937a62068de9007137ae6f58ded1c4e0a347194ded85360a9c70e4deb9c5e39341488e229bd304e49e04de7809a4e6a443c13904811a363539124825f136c07040399bce38346f388870d1a10349e08de7007204bc6fb4de7910e00e42068de927ba379c9e04de9910e4f6a6f3c12f081e37d2443c039110e37dc6f98de7081a314c31a86310c6e381400588651bf1379e20693e4910f1d3c6f18c530bf217dc31b83e907ce0be41b88de91bce37ec4438e0c9bd30dc42068c530c6e4f040978deb082237a44438dfc9bd7389471893831c79378e2fc85f7279900e620686350c62378c01c886488fb0a8c61540399bc600e423e840d01ca17e42fb86350c6218dc2f68241047e077c43483e706e620ac3cd87990291378e01c847d081a18c431b823f1caa37c46298637079e075c6ff888784123812266c88711cd09e626682789bb3314c6154dd78d4e235201cc03908f92356023912a89074f8c2418e22807300e46f6840f1bd500e601c93dd00721a3671e84151c9500e620693c10072378c72a44839bae0aa47264039828604f408583510d1a095c01c8e15273239447258dd91ca64f8c02d84832776022444488d4a733314c2078dd71c9a0aa46154e15881a384631a86310f4221a2346c40d0c6a18c4346813d18a64f2c25e87a1185638449f18e229c2318c42da86370b4a0e049e144bd8bee17b441584bc9c1f18d4318868d8f3621a223ec47d0d1a386c20686350c620c9c4344e0596ce10045c2479780162e42346ce1b01ca11f40a5840d0c6a18c49e8886506a217dc2f688150f2e1e643c7879f1c2a20ac70b8e1306fa0dfc3468e01220e4e623cbc40d279512f631a863110c911f66f3847d1c2e4f3c2068c5327b20cc223ecde7081a314c9e7879722120cc470d8e0f1bce17d42d985ed0b4a1e843cd87a31c26126470a84e31c2211f425e8ca08f2f314c70087971c0a1034615833105da380c1488e1b0f42384a9e7c40d18a638240878a7107e6002c54f47979c0200e42068c5306a20ffc473910504c61a4c34c8e131c2a4f3c3cb83309bc7103c7274335866a378c1508e26866b0a8c19a54018d9237529ffc6cf05114ff6700828b0546380c9f78e129c7338ac14582a31c6a4fbc72d4dd58f2643fa6e8ce391ba2387c1528dd49ba30aac14f8dd09c7338e471182a11bad4f961e793e4a7f71e2c9e542858cf20a140154e419c3e37541548e40a7f31b2414453f5a7ea18c431a88651c8d4fde034806506094fd670d8e2b03be0a846f253c9904e4f2441553f381d237ca9f8c17d04c538b69f88e391c3e0a3471653f1a7e2387414f8e2ea7e30a4c1458e22a7df1b249f6c06905110cd61578dd0828f0cd40a38262a7d7380c700828f1b9d4fa66e98e2d1baa0a3c70f4dd39ba60a2c14a8dd09ba7374c1508e1ca7cf395420f8e0c9cbb1d0c72e841f1c2d4f963188637047d1d3e2fc85f70e9d4f8e9f182b1054a389a9f1cde3054e37429f0c045013d4f7e9ef93e11c3a0a8c71953e1852e0a2c71353df9c3e39041488e2c810f043402d8086a7bb10442078e38a7b7103c70553d98f22386a9ebc5c71a754f561968868a7a7393c20a8e46a7a3382420a8e0aa79f))))) (q (q (q (ReplayFast.packedGroup 6 0x518e3fa88d688b71aac22d531d865a4c72a30c46b0a723902a2fc7d90fa61a22a2ec8590a76269a265c46b0a6a174c26584990d5e50dc415545b8ba614d432848c185c60b8438088c0a8832614a20845ea8b30854916944ea8af203c84083e90dfb1bf425a54558a1642faa29d0d30c09514621b80792891513e28584ee92ab14742538954a89b1c1c54f544b90a64af20a8c5cd02a151262e9846b0a6a126aa23c26705c55116084830090eb10cc43a544390b24c22a20c6ab05c550fe40483e921760b2c399543d912e047aa1dc897023950e621b86eca83f173499b93ea924f462ca0f44cb8a6a11ac2e98927099550de35586a10931247648e84168147214c051543581ca083c87dd0fb023950ce7328e690c9e397a992c53d264950c607290b2a85f10dc3e08deca85b14f4071542b8e4642b2a14c315056d469619f9306a23f236488f833a8f5f200c42691a50f5d509e3ec87d310d9451644791451095237e3eb88ce90f321e446f54258fae1ca441554238fae1c6c41554218a72436aa0fc829104e1f4484a541d8ce61a143f0541b829e13dc0a25419809a4e32947c66b251d3ff61b48ffca82f19c434187e0a82b00fc14454138bfa16f29ecc66b27b1395633c86830ff2395236fc6710cf21b7aa08c6c50dbd503e2eb809ea81b06c41d8531d81324c72532cb1b01062992a05c6ef10755026189807f1d05498e02a9262a80f0284748540580a209caa01c2cf080e0e629fec53923f14fee3fb87f121294fd636290fea7e71eec3fc53eb8b9a05448ee86ec88df11bc61244c7849e094c170428784aa0d2414344c38986176426351bd8fb6418a32ac857237a19529f3c85708494f960af8371069d4f8e0af83e6a7bf1ab413953dd8df61cba9edc6a3251e1b829ecc6750e5d4f4e2d485ab075d4f46336867d0fc14f3e07484eea79b4edc9a753cb80ca026a9c3d3b7270d4f0e0cf92a28b4b169430253bf8f7244929ddc6a90d5616229dbc66f0cfa1cba9d0c31d08414e7e2918fcaa6f74dec41d539b80f205329b7c50726dd071620381c481f303e40a6539981fa436a9c7c2c507d14e363588272a70f1aa43ef447388e614029c1c80310514d4e15f8306a3f714fc3ac91faa58f18cc2358c24a07b119c81e5285857e0c0a93ec105005549563f18f60a44b21548b1520984ca0baa8fec7130d1147861928426a34b46944144e3d8a6e38f28eac5071a9d471624f9255093946f62d4848ea34710e4837519980d2027a898ce0d1221449635887e0a1d30f8c1d08302a19313f4280846b0abd420631a880f21d20fa2831c8cf0b9e475282ec24f07052b4e28c8ad2a08718249974907a2fa241c997503f935e079a265c5d30a6a132a592cb25185540f625380e9041e48b42774fa79f4e4122755ceab1f39224e1888c2a838b068c0e28893115e17a4377865ca05b41347d5864f20853e9e7d3864f207d3a5674a8fb69dfb176c9424edb8fee11c48704eaba05a193c8184e95a0c6193c82e4e5d97c632ec0748aa09cb7213c8d14e55886615a42de4e53819a034c0154e518ba2061c8e24e4f85ea212a23ecfff206211f48304e4d868a0592725cefd0ae23b6a0b2c1ab02c9391e2d4927c9c8b0a141444e43835e01da6f9c0991be63742720c4a109361a9461e49dd891e451446b49d993b2277401547058a361c1421d84be9c7b1d649434e398e8620ec75e930a929704044a54e35835e02440f34e3381fa38c629c92089c5f200c44793310b5243ca716c7f50fde0d3a715c5d30a6a194a5eec70717b9389e0dc82229c4b169c3294e2381fa1d9c27f4e1f8e8614243bf4e1d8c1e489270dc60d25910e463e3839080fb068c03e407b90b201ea70bc1a923f90b4637d82d0850b09441424d719ace35c270ac513270d384e35191429c23181c864487d8aca21f22f6c6af0bd9383e3fe86669c1b1b0c9d04e0b8c3a4e3a05ac0b51d551b4e1e686d29bff06b46ff46ed8b9a1bb2704c5d52719237611888dc8b03173c2c04e0590123a8a46dc34711b5380e1e881b1273d38063a1935310711ce63fe84050e7112ce27f84fd08e612ca6ffc22911c530962b38c249bfb143423384ec927f1484263893f256d37ee1008637101218943024df9894e4ea245bc8b7081e10447ce4df790ba29a26fac323084137ce33c86710dca259c3704df1886210d48cc4ded8b9a186c45a4deb886a10cc29e80fd09f537a621884350c3a152426d4de5886210cc33c86710ba6153c37084989bc715144cf4dd9a0b640f4149901a9bab10c434186710ba2160c45a818f0fc1374e301882892cf15444cf49119d2a24444b38fe305423a926e8c4310866175c24f4dcfa396432a5fbc31d084520de41b82118b3e08425f8c32908552ae603f90808337152c0cd4ab38a3a15ca51fc809105121fe3fa887e947314c40cd4a37946e141c28c8a38946f28fc2868a36833710c421a819a950f182428384a7225e4ada49fc93f12e9267e21884330132175c24d49119d2a3ab47f6828f201d21fe0d885bc8f4306e41d842d185a21cca242c4670c2e172c21c8173039212144a7894323791e7e29191e08f270afc171837707c51bb630d85828beb03145ec45ed8afe118225ec2bf04ce0b82241c5d51bbd0126629804918550e262ed85e912a10cd61c586a907061ee43ef40498092) (ReplayFast.packedGroup 6 0x25fe31586092505208e8c4916e8bcf188c40188228b2305740c944e98b2213a44af44f189e613c42cd921a89eb1454aaa896f2a8a551a10ac215042616742cf85e70bd213d475e883c929b129c28580e90c2e03140f9820f129a230c463893d113a25fa111c1ad0456088a7b0c01500220d3c33b82889abb12042204d3d8216542c69e85291ab93cfe7b0836b1e7d556e0b992daa5834b041c355598c1a18faaabc0df1cf11666202859888e70414239480b901652322ccc6ef21f21662aaac94321f253c2936c8c724da554e75c858b09e5551e32086430bb2551aaa8c60b0c81553e2028e118a2a54744b78e1082cb080c0b252698fe249a270ec5c31c3938d62eb8e349c271e2c70947798c561de256bc5cb15ad4e062b393808e73182c39c53578a224d5a4c0c51113014a6e2e1929a88c7141423144858a121212a55d4ab09b95536926884895730f1c55c554b81420002a92c4ad0dfd492618986d7023e122c07284650b36492428053cf880a1d0c108522d83525492697c401080a34ba708c0e90a2a384432185dd0bb2162c109922d279d55266d692151a45551e2c7894caa8b1774320494d81d2253427855438ece235a92bc0e90a2a19044b7884b21f2250c39d9256aa83485462c431b880a0c6aa9fc5152a39166610982150bd21662708c5150c8254744b7449988da126241cc1771c21084687c86ef107220ec2f4821091cb101448c892111ca1bbc45592b30b3154f617393df05c131664b78640951b2a340408c58aa770afc18f82e6aa730d9440d428786960a1a347c8090d1d54de6e683891a6954d639287508ad715b42b5834eaa671d9c2995531907220ec2f4859f0b36085aa97c3bd082d19a633487c89c0320ec2cd8e00aa5b0b2405f5195915e23f487c8973232954ae85e82f70a5911ce2558472aa53182c3038dbcaa4701fca9155278a564a7a969c85525a5465699785dd23290e262e4819f080e1fb496483890bba0f92a92c7ed07c9241e2e48906936702144d955238782071aa90c6af09b5547e0748e16aa3b250c87c80e923b30854109859d23b1546e3fa94cd2919546636587f8aa2b1b74a8a55178bae472c0f555158db61a22a89d21f0fa61a243ec921ea58715a496155118e4a1382960d2c10705543e2958642a817502c4b7550baa162aec2958d3eaa1b19c434187e4aa17149c2928ac2aa131c842a184daaa0f15ac3f2416586920592a82c2812205417612a905caa070244866453381fa14cc25584fcaa031cb4415548b8956522c2804d218a56145469054ff861e30aa3a8c325262d1c762b38633095614c43a8871ca29318cc8a4525f928643e42f485e524bd53f622a8582a9f712ac71e54f981d24962a7bc0a10dce244293ec10124f953d61808307050620b2a77c73b0efd495ea779256a9e71d9c68f52578a2a495aa78c0e924ae53be2ce84f2a9db1d9c296c4ab0a5a4a1a9b8c8c721f23ae44b7937109dd514e28a8609074625bc87c894329d51c7638e9452993b1a248698c9ca9d7129c9b9c0e924bd49b646390f91d7225bc9b94139827604e43d6501b88d649b2801c6db09393b0e7619003051e406a860c60d21824f12a74c2811c8530b62d881af1859539e18f9340a9cb11c42de4e418b723904029849aa3ab147c8ea439f86660e7a87dc88321f5538e0b98576a9970304a6554e1802e009c0c954df816e0382a6ec8cf0b12173c4c254db8d5630f27c7cf7f05163e3aa6cc0d7248d097634c825c8bdb014c2f654d78a4a190aa6ac32d25bd47762c191dd119d4a2e94589209c9b06147265037a072210481b4ba3880210145d154d3863e0afc18054d18352100410a54cf8bae0634a474edd863e3b72a66c25504a20ecaa65c145029e039428184ee929325243c054c98c3e21642a98656a98f1f6c0a84e5b9bbe16a472d54c58fa249a2a61c203060a03dc4418e532983099417054bf9f7e10447d654bd8fa25232a5dc545290d45563ed9154a37b188c8de54b9867e4c1c005526d81fa49b2a5bc2091dd952d6392832d05d5121e2338505090d52ce18394b180de0a22a57c6ab0d5222d2a56c04b032925364a688cb041d52ae3558730a95310f48e854a781960dfc45d4dd9a1d6376461554a5a29a138a852c19f214a083a4a8c60b12a1241e3058906a947154424d4e4d84063932a50c6c90dc949d693a84dc9f871b9c7ea8f37041215c47748fc309a21172a4fc40103520adaa4ec3db116d485e2a480e28cd319a44ce50fba42e00aa4b2d0fb042521ee0468e530295055e4b2815710f5526e338802aa28b1fd48a254998fba114c2c454978faa1efaa3cc80f28f152563838cce992b18742a3865291ff1c1c64a487b90f623faa49c69f04c5178e2f1908ea9234cdc06e542f897e50bc40d548f889e26bc99b935f00ad49de2829276a91b21b491c548b8b5a1812a44c0d709bd521e06b814e9c4b18742978e250fcd52162978652a907153c07154818baa194aa3fc4531bd951f625682cb0dfd51ee305863ea8f31d5c91c4391833e0e42a3bc76724710ace2c182b3119d51d62f284bea8e73eb474882a11efd4976232925ca8e316ec4ee5429880206a4a14546f857e4d0aa36c50723b551ae2339458a89f129ca27446f835e11baa34d4570c09519e77f8eaf021a3c62a2cc0e9094e5162a32c9af03d5)) (q (ReplayFast.packedGroup 6 0x1b8436285cf0fc90e9e2d583a707fd125e39284de87ff001414480730b7903be24b86e6815b02b41ff80ef112a23aa71cd3691b12126a714c3bf247d02d61978233016a1c3a710c54f0ba619426e7c5cb1d4d2ebe0858081280d27ee203924a8c332164714459381d25554a1d42078e0e129c30c87430ffa18b423390d1248225142c9893d12be081c26249eb846e4ee24e9c94321f207cca7540f5835e089c07a821c931b02642eb8621088e032c2a294cf0936061c43a80cf240924a63f6940280bf017c04547e18fc23d241ad8ff28fc30da41ac8f5c8cf70de483e46438d461f82236d4db093d02ee00980ba81f34c1c9c58df307a20f4c33d80f9046602642eb892908da079c0d5834f0cde19dc321914d1db911b611980f90cf64e2c1e98df31252057c23681989253034c4c680990bae38d40f381ab1ca523be9ec90fe8b6725bc2cac7432ac102d633d80f90466026419494bb1be602d40ce81ad035606bc0d88e53263a05140a780e50a0614e431385b30b2a23bc60d8c09181a304c2e083a312de250c9858743036a307a477c14f0a060514072856c8b2b2f042ca8821836a2f12313c6070c1218345d745b3833a16ec0d681b101ca54a43138dc90b663072313d52901ca06c40d685bb033a0ca4119842107a655e42b68bc10b6715b45d88bb5177216cc95b8bc512de250c46b873b261515b60f991f10c8102d62eb8099046602d40f384b581a611b60288edc84bf001414486c9093d02d6119910d07a20f4c07c8099065252ec2eb846d104202d412f94db27be1c7c24f85ad000a4fd45be40bb817654f212fc0b5104211b4336823301320ca4a5d85d701f251840f3910d07a20f4c0cc80210ada057491e84b504be15448bd87a7093a0bf48a682e284bf0ca4a5d8bc104be16565cf8bb1176a2db420387ed0c12129c28f874326f5097e31c8595102a189c5e2863504bd16565e281b5178502d604c8233065252ec07c910d08da175ca30866d07a6079c0cc8021096a48f405a863502ba15b431c81b50c4e097e4078604816b11b43358233221a0f441e980990bae079c07c8199003a0a240ae860d104219bc83e8329297651840b3825f01ca05348bd81450a060304ab68c1f181230345eb8c1b094e24449be80b50ff60faa12fc60d0132175ca30823303ce059c88683d111de097c0f980c1029e140c320896f21f2552492f820f0b2a06a44bf8d1891df0f4c2eb8c09181a2f5c60984a70a0e244495b956f12de119494b482188da1a9c35094e68b672e7c5d88bb5080e1fb471c425fa182163c12f446d846644341e980990bae079c07c832929764b2c13985b30cee11b43f2849f0d920f4c1e8867720fa06642b686c527d2388461d45b3846644341e985b31be619ec04c85d703ce03e40cc815d02be43522d9c233221a0f4c04c83292976175c0f380f925960664010856d02ba057c2d9827305ae539a37dc85b084d1a060f987488b6709cc1198099065252ec2eb80f928c237cc33d931d05d654f437086fb093e12d4344872f0b6e16cc40287bf1042181233dc0f90466026419494bb0bae19cc33d8017004e30f434083d30c8606640f346438132175c2dc864323951a0604c85d72196373c2dc8643a9461b8207cc3290466026407c88ef263a45ec06080e513f61a0486581e50c8606740b3818f1c8627ac12f89d28d0327ec194823311de45ec072931d018203e41e983d112521a02721c68504a6093c339825505c61c8c3f08e488d031a14340824f0cf619cc12a8a1d212227c44f081a904be059c97049fb846603e4a418a4e91df03e412782510cf619cc04c83290dc224444fd40f99be608cc04c8e51065252ec9ed80d3019a394c43a8e352ae61604311956911de026411983291ca603e406980cd10ea4cd48bd8e43050a462c41588270e2e0b5c4288769060d097e0f9825f278903e629c80f8aae702641198e5127b6394c71a818f01a606bc0b38329297648f49fe9335029a45ec281854f2ae63074abccbeb07ea2db2ab9d5732aef37145df957587ea33faab9c0c12ae62ed45e08bb12ad62f0aab9c0c12adb18349e282bb12e21902ab5c615225d4f6e11980991ca20ca498e81452ad655b41e993db266955c69ec90ff093d55be8a682730d4e127a9edc0990bae113c9ba818d0b0e4f6c8e5556d813208cc19481451ca207940c69334aad702641198329028a394431194cf26694fd69f493f5122155a604c85d70936127c2a881290dc21b24721512f894e141c383912f0c81559e11790e4aa8f162c9cad39502393e767ce9546915b0ad489988ac81734f7c173888c80cb07b40f48065008a02e2a4dc24f293609ca80cd03920320a5c14a828b20da3aec80080470d4e09caa02c56d0ace066281fc5d1031a40fa494c1ad2479035606a814e91b30e04a0242498d220924220892911b1559628a9550a8d30804407863528d145862e89160a91f173ca475563846e003aab0c9430dde13c2aafc85714d155761be938c8193029c0644fe99fd23fe414b8fdeaa8f3db47b882ad1ef155161e38b2e9f3b3e74151829f1f693e767d282a71f394dce7be8f290ae23dd2949c03f25254a0e2069088873b1fb41ce518986420e4c3d24643835a08a486545d9928643e49b9458b8c12148432044ed9326266c4a188ab0c82190c2ec858b09d9) (q (ReplayFast.packedGroup 6 0x39e454e535ba33e32b28f7c40d10be556a598cb9116622cba5f1c7072b392cc62e98de1233e103459891ef17c62f7442b95b2a3df174c6f0840d26b647bcad9535b833e4d6c2e98de1233e56c442f88570e6a32c4a4a959cab63467c08580df1dda0314656535b8ba637848cf840d19aa32bc42b86592ab656cc29a8ccd129a32e2598c5d31bc22cc49ad95b119a156ce8cf955b25de1cd454d8a97289b51347ec55b1953a4394ad7c3f5233a321a9adcbdf03e645e447c8c96a2f3174c6f08cd09663174c6f0919f0216037c5ee8b3111fe32bc64c80c5080e3b9247fc1f30216037c47c8c8f22f23bb442f873511fe56725eec10b01be2f842fa8bd91dda217c39a8bdd1dd52cc608585d31bc2467c0f9880726b632bc5988167032e454c30d80e3117238ac28189d319714d6e8cf85d31bc24d6c06283f518fd4d6e08580df1dda217c1fa8735190a31fc9ad959c900f0f3440343ad879a0cfc1f183ad084156b62f992faa47b16ac91e55ab833e2532a65c48700f2532a96ac4670e8603a496a92a2ab5314d465c55a784765696206800e935b172c4d655a3887217140f98173090a254c65b80c50a7a2a72790c4671e41482e074851108ce067c9058dceab4342bc6564ed1818a3b4213ad35f04e94a4e30f86511bbe1f6c2f38a5f298e064445a823b099e153c94e47cb8f964a4aacfc3bf04e156760859556ab3700a400c819327d519ee3dc867a9f173e2c1538f689d7f3afc7d75599865e08b42145237808a48da454c8a91d311a4601a86908bcf1f6c2f35597a02a0a8c8065595841e25bcac9c58f07454be621c846299130cbc2134b3181be32bc5c98b3119122a7c0b892f8aab74b9c762861b001d55260f985c52ab5548e2e4807ca8bb17249bcc1a32a451c76310871ca5e30df41ec40b58aa202d26eec521253d18669bc826f0cc110661188bde81df0f4459783cd081a30ac1da861f122e32dc9788a9d00fe03bc007945d08320c4c66540ef8c3e377430c8657199203bc87580a11d154bc611c92f0922f187c5978c872236334caa4910b122e1d0c6655549965e321c6158a9d00fe55245ef819f172207cc0b892a321460702aa4cc2b165e2a7403f8c87290a08c45c885d30b9a05c405081971ce550f6aaa943c922f08e47108a6925d2329466089171959106653489a72a92106429d80a10dce43ac7565591846215eaa35c235112932ee5508ca7196251ac65d52db83e64b6a464ca691192269a8b2c6231006459248bc177129d222e2e888b4824f02c4093408b922e222c045552f861e54baac7c723147d25e69388978ab1b0f143ce558ba212161aac4c22f0af508462028210ab0f232c4de88c71d7203a4278c74309e14f9e2e9853525a24a1a8ecc23707a64f9a4a2c94511864762ac2c405042245a24a7c94f1c394d8e02a9362a613216c9844e2781f6389aac1c245280e0902979c401077e4bcaac0c3d12aff1fd41d854cb88ce129ca6590be89e7119c28884f291cb239495b521d900a487290dc2bf2a7604941834dfda43637f2abec6250e5a28faabdc173039155e62029182aae708b4802540ba81613620d0c05b0342070a4a7c94f128649daab7c19f03e610141f25569865255361168420a9c7184ca715305a60a5532952c0c513a6225c95255498c36173429a8e2b083a1942a94c191291d5486021809d29d7006c06e54bb8c2605cc10554a3861e047aa42c2311bc151862889202a8ab185c0629454a877188c302473983e61ce2a03c1ad2421500e84a90ac968b08dc2ea83d3031e2d140f253f5800a13ea9f4c31d26a54f6e1f183e904064d9a9cac2bf1d8544de9ca8640a21f1d9c42350fd8dfe517a802c0fb2651247647e891c9e4f0c8c21346bd8d7a45f2781c4d126d13bbe35883e306ee44da032c1ad00c9236635888d89abb095412883aa8d231a446ae4ec38402203c1f446638cc6401416c8f028cc70b7416d8eee83bb443c89390fd0cc6077212bc2571fc20a74761425784ae0aa47614f21880a067ca2c4823894e208c2774e6f9e4e3c842408e6ea78b1a8439753bb8c42111c26d538f820e212c87fc5ff0c0614042dc82249c5f213c7174807867e440c87f83e28e670e1488488b488bf1f6c311885d298e269c6f68661104e064435584cf100e117c7628732a6fb04340e1537b8ab622ec2ae531d83e6527a059c0b301b94b865f592cb983a1f1c60952b59dc2043474152978dae3e9243fc63510fd3ff66b18d570f8e338a79fca4d142e1f1c52c4c2d9b92340c3e38db6835706ac616436d9e7e0db47fe523f8122025c90cc02b11064e3a0b7c71b02dd085e233851101d2085a1a6c5172aa9051e312872d215900361a688e7057a000c0068146869b441447d834ca40b08c411051dd8e86145c3fe879f1326472e4a186ef2276166c41a43ad88360eb28bdc707197d443630e9484a1ff0bb421050cb8a3e19027aec85f25cd3ace42f8eb29d4f080485d4065845617541118065043d394617f915891cb55844b748719232239443886ef0b1a4862724d2b5109501ee2a3872110b2187c414866100f617fca904e43935e47725a2c61b135e4faa567c0d101b200aa546c1b912ed29969dd8589119e135c2e7924691d723ac546808500fe2b3a475ca65168911863528460912b175432c41618dce1a8c0b083730f72) (ReplayFast.packedGroup 6 0x334430f8c9f122e042c11d85d513a21ebc2f0865117220fbc5068a09190e297c40488f7198220a43e087d90e0215cc65b88ff2662334a2b9c5030a6a382c6528cad018a15ca2f0c84f0c9e2e4420081a90c5e425c1f788c71196334c643889d137a1fb447f8a5f0cba20ec65b8cc10bc21cec4a2846508d625742e18ca4928b1f9c27f8de119591ebe3d7885919991ebe64f84010352175430f86510a061ebc4228e0b215e2e3c6518cb503e6425c1f7846701d2085c46388cb190a1cec75c89bd14be13bc65f85e50b86199c9ab8ccf0fd2210a3d7c5d50c3e194464f8ccb22ee14ec65b84010a06547449d80e9128a139c08580df0c5e15643d78b87194207cc30b80c5094e37bc66147af81d2534446589bd118e3ae427384010352042c233895509de280c50285e50cce1ebc65d49d180162e1248bccd11536245c0058af5046a29c248bccd101de2a6c5ef8917037e325c7738c9f080206fc11d89d11722425c1f788cb137a3eec3278a0d1412321c66994c7032206243f6883b266a1cec3a184b3196d3eee7028c8693a317340df823b193e187c4278803252638844d390f30a92566c7dd89d11c5d3eee1f78a012661245e6658c9f037e33440778bdf10b2232448b4eeb882e45cc6e7491d8102172c1df891d038d3a26427938299330c54201870f22d12a6e0778cd115362f7c64c8e8925d2485c42e8ee7922e327a744cc99165e532466585f50c3e32b47448c9f10ba29a432b8cc12b462e42744ccad0bea326459785cb192e06a4a648ccb08020efc7448cd3242a492c48c88af196e105c0e3853d01fa0c349cd4e89909e29a448b4c99a992332c64b85f50c3e382424185d5276a327c6698653195a326429e924b196d2a6e66880ef15362a7464b8bdf0c3e175432985032246382464f84830bea32640d48b911996334c0f983ef0fda48548f783e5190e24ec65b85db0bca297c2978cc1195a10e406284c0999b002c5c74a9b99a203bc54d885d0bea11e40da8cd317be33345498baf164533362038cd110ba3efa54dc5f5193e396c5ef8cd3153a2cbc64b819f242a0efc54d4c998802101464d4917992e2cbc5c892f3198110a6250849d089621d2077ccd10f2e333464c840d10ba10a4744800f047208c422f89a71722321c0b88a9d10ba30ac077891700fe3d8c65b8eb70a6a48da744c85d01de3eea214c85d199a326430f83b51d1217d4664842906462ebc54e4e89999a326411c823108be321c1e38c2a9c7b1b9c8758fd69c03041c937445f8476117cad34de181ca426266ac657134e569a666cc99165d32e642c8844995f147421c9213000132ae146902e99531f4c90e4c999c121e5a5f1d4e32af619a634d866897c356846524bdd8c02136a5ecc20128e225da5cac55301c52e263f8834b075d2d9e1e885d1067e46740c791970b052cc61e8938a964b0f44944466584221992550c64f1df11f36a31833f079a1f348814a9b915e373a54bc1ad044e238a53fc1a9059e0e72412c439104923fe28b91ee8e1f1bbc4a187430a2e3802322c0e522b117d65988ca50bea2e448cf870f01be38247ae87350c8a29fc54b8cb110ae2374664889517b217c429a88ff01d23c5c42382f7084d2a5e0628eed1dd6215ca4a8cd494ff1cd454b8aa11536215ca2646458e1e2a748cf8e090c8a37fc5ee4645a33e1c3c06f8f5d1c12175432283d1036207b4615807914fe23fc29a8e2b2b5e378253fca7f19562a7e28592a494ff03a43a183130a2e50f247fc73519522f8c65a46459eba467c47f8c99195e33346f081a9129a56a22facca51662327c5b385f5172229fc00585d507e6467c06f8a9f1d12191471586531972140c2a691ef1999191654f919f195e03142f786451bc23b9c2858e3d197129fe5c88c9f230e187c8bc45f597222e245f085f5040229fa2facbe1172a2e248cf80df193e2c9410085f497c3002c7ec91c917c13f661f98c9e9bc3333454f9035195d2e5664f91771bc12e264708fd896cf2cc42ea8b671bbe002c5ca4b67994a2cc45c48b67193e37861f988e117c12e2664f919f1bc22e24658848307e632ba6f0cc9f273e17bc30f95491bc22a74665854f233e1cd466887071f9614245938cb69bc3327c9cf861f2a9217bc8cf810b01be378429a846b09f64a1c17b92ef0a46332a977cee71f46031418a8b8e9bc31cd46f092ef17162f8e5f18cb8aa934b9c4298cd29bc337845c752ef8a164bba9cfc5d51c56461c32985030a9a332c65b8a9d25df2e44411c0e9062a25342ce8822a3df101410a4b6791c22d9a7ecd1870c3e2f8464f83f316cd390649d84c48e1f520c8cf85d50a9e4bbc3878099083607b472081e4843b03ec10e42158e86561c074821496632cc46524b9390321dfa598d1ef233e174c5988c9f1fb2194c87285030f2e2e4c1f9939e97271dac39a8c9f171229c418a8b930e0e0cc47d3539f81be1dac64f8caf17262a7c0628b249fb347bc598861f1fb2334281ac52320693a268cf8caf25de037c7448a9e9fb3327c1f9876b233e187c39a85ef17262e243838fd90c8a4e7c5388fcb0a122c9c5c551efa3de2e42592c331164a3b828f7cb3123dd4d6e2029548a3df327c665917722f30fcc6684de187e63332598cca523de332c8bc935b172247bc59887070ba637848cf87352ab656b4ab3555b81be)))) (q (q (ReplayFast.packedGroup 6 0xefc1ed8ee2813b026c523811f0a86124c51a89c9139a279400c8025003e467c51e809d010216744f981091945167621a85690b39026e2498a35023e279421a85690476026c2cecdfb1cd5026e08f849304762724523854301b629544f280190cfe00943388a4301ba03142ce85d30136191c3278ca114b21cbc946409b88620064219801f013516764f289c91486031400c802501ba291c08f854301b6295428b89cd003e28f404e855913b1036e4e489cd13ca0064012801f01b63b9c52180dd147a0274062850b010250ca249c11f139a150c00c8025003e1674084823112da036c42f8ee714860374249496d8a86007c012859d0212237452d8231122e2964ac88a210fda238c0ce8a470cfe19e452a87690e8648a44db8a0d12064e8415f831d250a0ed495083e28b3b291c4e485430b3a047c4e689e50ab627cc0cf81f3041e231c75c8dd314aa25b44a68a5b1486215c85790b1147a1cec2794dd39392036c7738a4312aa28f24b6c82f13ca07cc08f89cd033e27242a18a470cfe19e452a87690a2e25343a192d51e463b44521459d81ca03a44f9855b840248122a1c9c9023e27345288a470a2a156c52c860b0a8627cc2ce80e522b23994510455b8a8627cc100859d01ca291c4e482250b564ca45288515023e273400c84350ad200a40128dfb138227941228a4301ba29340ca80c502e625b476f885b0ab516762a189f3023e291c2ce8a591d4e28322cec9cd14a2272428a860b0c7a25bc4bd88a10b3a296c9298a551ba628d44f289ff00fe046c06080c5148654d45064e6f87ea42426e9c9ff00fe528a2cec80f0402167243fc3f31469167685c8a0c8a87272408f89cd14a2291c28a80e9033e27940f991f12251047e5238025003e3a1c084811f13e62724528851501d2279430682170e76150c120887f0b1e16740d483a326e228844b794631286296c92c8a55064a28ee9a98a0c90ff2944306851501d215b22a1ca5113ca18344e4851501d215b451d89c90a2a03a478989e5042e1cec30681f3003200a400f858f0b3a06a41d19371144225bca31894324be296c92c831b14aa28d478b85430d1e0eb41e88dd3013e06640f242178c1a07cc28a80e924da5554aca411f948e272474389f301d2007c01281090cfe15a421986790baa047c51d82170c3a325478a876910fe19547888a21080228d210bc5d513ca28ec30e8c9514aa1d0c10b8a5b0caa28d251dc9e5139200640128a3b1485047e4e48e8713e6291c074801f004a042400c8237146a279408f821714aa036c52180dd018a142c1f98ed3141a2964323864f2b1d085e39d874314b6203c423884f1cd5047e74389f313ca07cc11b8a351392175452380e9003e0094084867f0ad210cc33c811f1cde29543b48517104621fc5218a210352100410b8ed11e3939be4f281f3139203a4a2580db14b6290c20284a70a1648bc109411f93ca27240748019004a047c06d8a4301ba031476a411f81d210c452a83150a2e208c1a68f231486225c2a0811f147a1b7c03c8e6e9da3150451e4e879bfe28d44f28a0d1d4e39ae1f98a589ccb4a7c4ff4ca381d239aa51dc0dd19451cc606b873093b3020473249d5879a108a4e2c6e50f4927063118431003200a476885828927006400f809d086200a40128a69032a124c4ea89d9138210e40408e868927271457184931475271621881731e663b6421c80c51389028e2d480a29fab217c9dc4ee788620064219801f0ba6153404d4ed19bde22d272fd36d24c249da72dd07720e2193c7ea4e278862006401486ed1bda37be3ed81929bc308bc97440db8862006421a802501b5125e2a580d7092d374e3108dd49b9f15a421985d110fd026e04d849a99ab150c39293ba999b089c7134cc3845e485a65fc553045e038a06dc61d0a8e136c26e872501b532ee4b7936e996b0a241804ca381d23b42650c80917c131f62e8858297c318dc10092c2971f186c6ea4a37845a389a4cfc503133e28da5c5c1f324a24a525c3c5c723252e162f98dd2970720249d1491390e6244a57ac0e9112e45ba54dc623116929c630e8650940b1c7c8fe4a038c3e1942451c37b20f20b8240fc10f1cbd121e2338439094e121c40f84ee8b43141423385610c1e10e445189590b4224f44998eb929952746191825304a203ec180495d853e40424a2c3b9190d135623384d4923b1d0c8e548ad8a261d0c472445f88be03bc35dc22f200903be077845f19a22e4445686bb122f5214459c5ab11c51aee4568c9f1cb62a7447085f519a61aec20188591f7d22b6118800a8f5f068c48e46bb8d762cbc6658cd303460c542018eea8d770efc59745738fda334a077c0ef19a215cc4e845e18d7622b22b9c45f041a03bc668861f10ba382420c8cc9164617d42b98baf152515ce91e948488bf03bc6688a9b17be15cc64b8239153a17846658e090c3e08e442e8cd508be178445981f30352140c206800f0b9a45dc422853b0f5e31f463f903d19011ebe704861f0472217466a81a908be17844599177081a003c2e6884503e61eba459caf5171e2e0c1dd91770a762e1c9058b8a8bc33824206800f0472117c30f885d19aa2e440f981a90b9a382442e8c870bc214d470587af965e329465683bb02e222cc6e745e18352382442e8b2f196e0eec905894d17c115ce5ef8a9b01de) (q (ReplayFast.packedGroup 6 0x379a05ec0bd0df937c66f88028947328e40144e6b8c4a544a732c625243d395e2f794568997187c2654e498a2e53e249fc609127d389e319948a925306a44944e1f840a42026fec0d7296937ce31295089bd3171ca6b4de58b9245f26f1c7f1298913963fb84e49ba7187ca214cbb8c36507a65ac62328451116020844489e720d475e84f299571484aa34ca38ebe1bfa62cc2811ca52e3e84a93fb16b70a0c1d8437b835a4dd40784279902249a2004c05106f62232001c009000609e483d4b499ff20a747ef4a6799d6340c2918aaa94c71884a7e47618ec2413214cc29914c6429c15682ab1d49298e14c8ea1201a0abc80a42998532298c14a82971d69298e14c8ea9053a40ba14cc29305360a647564a4794c6291c7f4829305363fb2531ca632b2e0a7c153900e94c73f7c7ee82ad1fc5291e1458291195528f631b86050b62087a51dca6314ce2d6c2918b4880671a6401949d989c2157422584e2937f19bc8d449bb91c616ec46b4783909a1e0a41fc767020e4c149c7883f1c91267e3b381ad020e4e3c11285b723c52646401884d108d030e30980c302f2082a3efc421084a0cbc430467f87a600643418671233a0cfc6ea87df070a469489540db8cfe19c406d496d86fe10824b3c61f1012510a4adc61f0cae280c4a9c5d5047522f625388c090ff217c8f04823803e0a221c0c8b50702160a3a0c37506ee162239ed30728de19ec2c1473182e647b2382c62319411b7e17e8ec28cbf0cfc1e692c08c7b0f4c8a540db9bd21cc406d42158a2e0852315c5172b0d178e4c98e1e8b3b558462c459b8a0e18242c6859b0746498489d4569813243322b2c5c724ee250c65d456386424d4a2a1c9bb1156559223fd583265110b63a187ed10690eb63a18dfc833705cc7b340ed8dae463204ed183033e103c4b1409b82e638a2014c4350ad2026c04e802913e637ec52c89e501da08b443f40ed805227cc802809a81b710c421a85490c3a1372014c9e5033603b44e6819f013a026c2188019086a00a40f980db14a2152449a861d242e467c2df84dd149a065451e80c102e6254ca5d8f35117a11fc96640db81da027404d8431085a036c24b8a0c81b703b44e68a5b2af228d430685c90336067c04e809b148e19fc34186790ce229543b485130e863f6c31e92c91f9a25cc510854511fa0eb406d909100f2197a216c639139a203c2168a35230610045109145141a143606b872d2a7512162d589c0833703b44e6820d013a026c4f2819b090a294411f842d8c1a10b40f981b514b20fd450b819f0cf2007c10780e50646283415f91a51969121621884350909066e04e809b086210d40cd8a51090b152430e84dd01ae28320cdc0ed139a18340cd842da1f225bc997419b83e6296c33f86830cf219c48438a21033629642428e6e833703b41068639047e026c4e68323033e07cc10780e5013a19fc33c868f0a8503b604e809b148e4ed46f18a51147a171c28680ed046628d44f2860d074625bc87c842d14b64f3c39c8a5503362962076c09b013a4ed45288a471bc628f428685c701da279430683a312de43e42168a35036a29641fa8a1709270f4c9c5442d8cfe1a0c33c8671212e2884862811f87de4242076ca47013602749da8a511bc628f428686790ce227fc37284930862006433884970a960c9c8958fa31f920a8c7bb40db94b628f452384310cfe19e452a86df0ed21d0c7e38fd309023a3a04ec09b013a2a5c4f980db1be628f206dc0db14a2171c5238467013a026c4cf8a430c56047c40780ed28f245d49698a2114b228d44ee81a92aa21fa44b790f90bc62562076ca470136290c04e80db023e203c52885c708ce11e4304899f094e26fc3158431085a29542aa936d1cbe25bc4b889730e761d0439e8943127a518c42593a90e0a28843f480ed01d606a44ad85630aca52a472b411f94a2171c52d811f14aa1d0c72f411f864e171c253936f12de250c9d4927701ca1cec51d40db813a290c04d8a47086219e4338823501b628f4282811f13fe1b94249855301c62644526449394b6291c33f867914aa1da43a186d71fa5047e11a80db147a175452184310cfe19c4a258ddf14aa29645c7872f0e0e477c52640db92ce379204eca470136273404e8a5101b6290c28389e5225225cc47e896f21f240144f98493142e12145109097023e28d2249c5c902e245f41f78a0d076a4e8451a40db939a290c523809b013a294428389e5225225cc47e896f21f2172433f86830cf219c406d822d13e6067c0f9820f01ca0c8c08f8a21092629640da8485212205c435e885b0a8728343b4935289270fd450b8485a34a283208fca430a0e44a44b790f90c1219fc338929914b6203c0da92d314b22954397912f141a0304a9d40db9486291c04d809d14a2141c11f8201146a273452889e521be03ec510822503460efc2d5924f149a2704735409d93ca2734521809d146a08e406d8a551bca142451e8485149a389caaf8a59040e296a06dc23910be154c7ae8a69147a141408f409d9486036c52a809d0a0a124a04ec09d0aa6047c249ca3d22ee39aa08fc9cd086200640148a4d032a05cc7b240db939a290c3b58de5147a1214526809d9c4e39aa04dca47003200944e4811f139a150c4f28493146a036c52a85170136027452180dd104603144f9857b1442) (ReplayFast.packedGroup 6 0x1c469af8ed9271a5372361c673283a4132346c5cd279a52bc82646278c3a452230ccfdd1fa62bda1afc36706bd11f60a68043029510ae313863e878b1d6499c4367878a0f0c58f435f96723b4c671435590b600241198c88829f159c99b94de827330dc6188519186504be3da87f8824b04bc8278ff306ce4142004c32f00121b0c96e824f0e460b9c069885b0cc2053c09d8139024a1ea4145938d0e9a517a0a7c32f00121b0c96e885b0e46198417380d32aba2fc2097c3551ffe0d7c83240e18022006c0704009865e053c42d8009025e10ac70283d908fa30acaa2894518f510ae206800f18563dfc7eb82a31f590f7e40483ea851710d41ef40bf8bde17cc05f414f90b618640b7912b00a24424197800924fe10340a7842b237a003a0a7c40d06fa44a4388400990b60cbc3ca828b029e103400784230c461864004910906fa16220a7cdd70d1a053a145c12f065e216c615899905161b0c197812f10b6103400783d90fb619843c28303060e1b24a58429387260c0a145c32f025e216c6158293138a4fbc4ae90310516405a4aec28d12b90a4e7ff8fef05560a4c74e93ef1fc927164e28eb7053e3aba4e2c2a5165526667c793ef28e52016219843509f200a23cac85b0f2a19842a8812f065e201421592f110b6056c3728c2b0d923e3a402c79510b610349ce8a3e8d2b0d1434a47ab886610d4014853f24851c6e3a986db0f551b0e361885b025e0cbc70283d908451b0e361832f10b61034388c00f084d1b0e361885b065e109c388812f07b11c4642d87230cc20cbc0b787d306fa4b7c09d87a904a60e4a361c85b141504be0979150827304ec09c86c30f511bee31188050fa2209a097ce670df60cbc4e28723025e0f8c1d08301025630ac488878521d104be4cc862310b6378c37d935910122714388871b0e421c8c1e683b51cce08e4197812f05f20e8414183e722be18041efc433226600a2097d3590726159c1848efb025603f401480bd1da204bc30283df076606746438b91198a1e7459749c5879a1bec4cc8e67065e216c33087d70fa227141719173072609547918a00a2e71ea40988306938b094c1c987a90262154418482831389266673386fb081a003c8a883cd065e216c39192df05c603340698661027204ec12982c32a1a056c76887a913321f9417d87b907650e4e3ac802907253bee3d5813106113bce3919340804f005c013819520b922a60f9819f115252ea733d2cf1ccd3bc606982729ccf216c8b987230cc246345c14839963e30ec637883918d539867308297052a399a730ce61055e3bca731ce631de20a7477d518d947e188c56f517390b618628b4c56728751bee19786fa9f1f3e3c7d651338a7e13ea897c01d00220662251d271094509d62e882748987146c21c84c29537041c01442758c46469c13a8a9aa253188c2c45123836207ac2d483aea1071b143724fb9833e243a7a4c1731e913ed60ea8045032516be2d885af075d3ec6335920c9f5f3f642c892e29f171b848a18f8a8ec71d8c7c5c7f311ad3e167d78f8b1f093ebe7d78fb5051a3de27d7c29105363dc27b7c52b2572420a797c02127613afe75f83531e5e0d841b28f6f11b23ec275fcfaf1d7e0d6c1ae8f3111b23ee2797cfaf06c63cba3dec9930efd17861f187bd07d1018689c913300c1000e00185e09e533ca47b883691e613ca61b083631e513df67be836b06ca3dc27becfb906c23df288ec6252a010b6630085f305b2529288ac49f0ab143b633782729dcb031477250a7835e540a843c80921f51efe1a387be9fdb421c15282ab1fd9421e81782a11ff142060cf84d923e643044b9810d259915de0bd8576a0f715c440d5077912e227487c89752b26083a838c239242d402e698908b1a550d5e188830f15d50d561aa83572015415e15e83c9077a2cea46fc62311bd41560dc9272a09b37b48768150a07b038c20e89a6857b2c7c62a83bf188902a6054828f057940d635386e0a02b00a49998768a0231f74467500fa55e17042e28b5ca01b37b4a3f844d0ab1126e24d86e69fd3094412983029fc74d5c9514fdf802248d27eec17b02e22cfa7ecc013241d26ce29289b282ef05dc990476da0aa1db482b4fd382ee2e927e6d4af0d4a1e924f5c85713d51a9635286a311693f1e2e08dbc956f34cc2958ab69ecb173c1594f5d84564ee27a3c5cd05653cd636684769e6717441594f23a9c21f8210fc1ad0456087a78ec19d0f393886710823a9e2f1ab4354836c9e2b52ac39a4f118a5e12ac91191b29e070fcc22f4ef786ca0d8c1fb4ee7879e07aa771c38b103a0cd2633c2bf185531066208c67080e2f4276fca471855050609593ca826f050409b82e489371a9424d424989020922044c05b022202222d2c2e11855168e2d185a49db3261446c88b49dab1e8c2af4ed3879230ea6b5c5270a5635aa6b4cd690a46147c5684d69959614ac6b4436d86da0d8c1b083651e8d0af6379805d22660af2768c7f12229392e7258ef69d4b08049544871880a21c21d3c5bb074d165e407933089d3165c2744249806a092205dc0b1017515b6306856c810f00bc04347318b821cc26eec6091bb93a3e42d91e09d0f06c4ac04e6f8b8a55ea34fc6992239111634f8444922f08c448b4deb82523c0a123c369048d378e4088de29bcf37ac01446fd85be))) (q (ReplayFast.packedGroup 6 0xeb60d489c507a64e2c57183ad13df36dc6df852b0ada03940748d9f13db12ac3b3924d11ad271667c8dbf036a4bf24dacdff182618340f989b5138a34aa4edc31d13af218421149c5a59223e47e349b58d1e34ac30687ed259207bc2e38db70e761d0c6bb852d1b3d26ae3b2875f12fb1a24395944692db11cc8e0830683030364a604031977206045aa80310c7225b48b6897c93330fcc6de497d8c72451c6ab89472af236fa4b6c181006252e40c08d5712bb0fbc67c495187de0fcc67d494787e630524a2c5132ac124961fa8cf8830300c40c088f1881a229e40388a5a34a003a0c0d2ff16aa00c46c781810372446c31288090d1e3284100857b22b238dc9ac83e707d208b4072834b15c6229420f841d09b225bc4a186ef27260be41d887f7213615f441586b10d46291c6308c6d18d2318c27848a59012189447993af0fc9060631c818126b2202419f8807079a1e341d5823d05960a0c17d8e6b0a6600a20c0c1811825112e3968147260e0c7415f822195be0b8a0c0c5c919f205c4840809595c6143466040319b1e02541108b550896363c0188181173907e606b953a8303342c1f98d2c8063172431c803103022eec5d2947b12de1bbc7078bd91779060601882010c7206044bb81f907e618e45ec8d5a83f306cc0db85b90b5613644b988fd12de1bbc3f68e0f0ffa20d4628873b146228bc0d185c9078251740e38ae300f2021407d85331a76352c92d8743064e35520c0c4d912de00c41008d590302370440790b919a106061df86ef219e068c3f6866708060e643fd88f08063068c2e48351114a275c4ed8bbb174a2daca3d83bf080246544b7917d038e254487c803103f207eca68818100b6229a452c4d912de43e4452892509b225bc87c90971aad24961f98bfc914b305484b8d588897112c69547b5857e48441838301036e4ffa3c2c0d7097a1c64a9d444b88962ee23a6c5010b724842225cb55089613644b988fd04024bec3da45b18c722182225cb551826068c2e491f301ca13644b988fd0346172463583c128ba071c5718079010a0c8c6bb85450292035c66043ada57e36fa110cbb9044202541d68d2d07ea33621d6c4d912e623f4a918cf88443025457f8b5707ea2cda04acd8f04421d3404a8bb8874f100c1df85c9074d02565aa8d2b06a2229404a8d570f6e13644b790f9212e202460b89ed13de2f6c3b1872d028e0afca13952528bd02560d184d912f6248c4b988fd12de1bbc86785c90fda0e2404a83bf1c52100c333940b038e0e740b48399082e01763ff8295223e017204ac7ed10121bbc4a186250c7228bc5188d5517fa08044bb85ab0b6216e40db81b31bf6452487d84a51a961e141d680e51a7611fc2258095235522964928dbf07121fe660987b79d4e33023a6cbb904421d343db8d0b07de33623dbc4d912e623f44b790f92a46338484b8be71d4e320a3a6caff167e0fbc59b42218e9a19644048d8f0c4a1a3c5aa8221177234ac26c897311fa08b43dacae30f2b517463542218402088451e84a509562ee426c896f128603946db8d9f0f0b1d0c9d3474d8cb22d54388cd2b0d870e24609468da53234aa32cc1b51b7d16960da8b58874f09fc20b85db251508761178ddb0aa617cc32c85ab04390dee3ac93e684ff199c1df827e837b513c92e90be825f08e4a4185cd0c3641c409786c30e2104be191812e826f0a44750412f8472520c30d910b0dce0dec09b80e30a7a140caaf90711bee17342b386310f0a0e9c0088015135e4cdc0a287950b4a1d343da868d025e0f3401f80fb03791d36175874d05c11ed63738c2b21d63fb47568eb5053e3a6a3cac61b0b9a0e9c4d78239266e520c88586e720e237dc48885a58b4a30ac175874da95e4f721d3c239290641c49f5878506f6186c071853d1bee159c318874d0f2a4f441d347958472520c83893eb12da1e123a6c23901c614f4aaf861b22161e143ee86a920e204dc281874c8f0b08e43c2880702a21e140c485cd0472038c29e955f0c36442c8389483209a19ac33687690ce619bc45a80531bce159c31887f907fe4cd418447858b9a186c838823929064134a57910b026e038c29e85032abe1d366fb94e70d191b0e4c283808d1b31fc6428c8b19a21a3464043a98f9600fc3fc43a78f6e3eba1bdc23901c6186c885955f1bce520c6fb9071168a1b0c1bd81370a7a0ea41e88d0901c6140c681874d074e33aa3a6cbed19da33a467989fb19bd0ea611c94830b9a186c8388b450e22442c6fb8785026e0ea461c83231f390ea611c948320e204dc5a28ceb0472520c6fb90712abe038c29e8137168a34242818d07074f1a3467841378e9a186c885813707ea2f02097c42112220e9c3e583a9025d1d363a682392abe04dc1fa8bc48f0b186c2e6909d0d4a413232ec7fd0fda06a4203865d136a26dc25d8903103654e498a474d8e9a41c411c80e30a0604dc34683f517611d3609b823901c614f41fa8bb48bbf49042ef88a48d1b1d0c3fe86150e0e129c8e5893b135650ba09bc137047237dc07185032906360c30d910b1b9214f46d5955f1b9a41c46cb90d1128e24dc5b08c7701db172c04280ec826f08e46fb861b22163724aaf8dcd20e2365c071853d1b56520c6c183510d861a346f385cd06f630744fd8d3507a2380c0d88b251db225f466882c1026d) (q (ReplayFast.packedGroup 6 0x23ac0508e6901be0b7416f91c7260e108c7578e9d1cf60dcc1898369186910ee0cf894d1b3d0b5e42e890e8297052c5aa420790ae109a0a5c14b10720b5c6088db915c613cc6c780c5040e10ec6dd4207801213cc42b82070e210b5e41c82d702962b8c2798d8f001210f460a8d7908be067c15f894d268638ac6d0443d89e6363c0a58ae310720b5c00483f50d86081c15f93431826067c21e894d1c562e746d14839907236f249acc2319b120e60a58c1309e600241fa95a5040e20e467c482d8eca20b241cc8f1168910f65ab91a519c9081e15f83e3063a4d644078857226a123c8588763040e4d545fb90b907b216a42db875d06de405417082e30d5602cc3508043093d0b5e0a5847900120b5c279883910ae36fc6de843d0876304221ec47915c60204361831d014210f474142d79b7a0b5c49a8c111b76308c69988f1136924d60a58ae3010213cc6c7851d08f20024ad2831d2a96193c23c8ae301423abc21ec31318d50b5e23c814b15c613cc6c780c50012215c6de8711040f215c24785a92162203c85c87670be61564328414b8296081c00484f31b1e10f460a8c11180a305c383823921ca17bc2a78d8f164e51bc16b8b9c887b00240a582071b7e08e421e8d7921ca17c42f990b90be910f66118b591a550b5e28487351f95081e00488571269052e004893510ae11e411c84f31b1e0c8c6df8207173a14f407e91f90296480460982d7087736e46118bba85af363c28d8f131f8210f421d8dbd0e0e3f2c39a82d705be3e547bb83f521412e766d08c0b18460fd468f880719dd081e5ce8c15040e30425cec1f3173a36e447c8bbb936a201c6994b9d9b7a081e2848206926b0024487c2391e4d20e66c78ae3018a020477695211d211c466c7873501be45ec785400980122ee21e5c3c70795133e0628caa801300245aa4365847a1082004cdb1099e002410084f31d4e4bec1b28d8f126a2b8a1b2cea7081a003c2bd4009899e0d94004823d1d1d0d966d884cf06ca06d43888dbe86cb36c426784f31b1e36dc49284d912e623f428f8cf902e2304c0cf8de5121e0d9441c4925a6b20cfc1e6878d2206455c4a88f9b05960a0c17c82fb0a0200a4a2f44cf899e2d52361cae309e6363c206873522f6003caab44cf9b62249426786c296d71e6417549359926377461544cf8402136497d84cf15c51b0e5aa8db1124a24d45b586c317e52dae26c896f0dde43e47638d2a926b24d46df49259b7a23c449249518bfe18041f348bf90c222fa49ad2fd19f24afc2798db1126a34ac60981a326b213644b790cf0b92363c8f980e519824c1c15f831d06660d1c18383010e761d9c13b802910da12f413380c105c643049c3816707160ed41cd859b1b3d24d697e87cd19f1223e26284a521910e7e13b839e89e72dac4a884f3122e2174abe8bda89e72dac4a8888f1d66467c30e86551b7a36dc6df8c131aee1ff42bd88e30ab634ac2d580e50fda24d43298ae30a5e13cc6cf4b6b92a22dac40a885d2afa117a5b5cbb912a2223c30e86551b7a2d145acc80712492d5e6bd8d7918463442452c5ff0c0242e2447c40d12a208dc447885d2afa003a447cbb912a208c46098951046e22946de8b5503e6223c5a2cdbf184634aa447c19f04722b8c4078857111e42bc2d487e91aee382c2e58fe31b3d22964a88dbd114a249257bcdbb184634ca452c237081a2292524cdb31bfe303c0f98a4915ed292e6948c231b69292672683d31b6637fc6078a4b14924afc6da88f91a5206c451ec33f0f1a541451e4947928e33d22c6c1b10b192bde1fa8cf49463126c25044f38e8613ca4ecc85d17ed254625b80311b61251e1fa8db28f2b18344ab45b387a24542267c97311fa1e54695403180622ee21d6c5150fda100c38793030e8625bc4dc95532a1d03ce8d28cc0819f393419f913c812b033c257820501e654b2018cd8f00620eb404a8639128e254460988e1152e560c57180e5020e2bdc2d98a3110d645e430688e100522a5c0d682011c9a18e415f946f26b20fa493985ff03160364132818113b20c3419a913703be015c10484cf1ecd16ce57b860d1a9616cc59fd395193d2bde29585151b3916ce6aa8d5b0b6619024a3c6391b1e2bdc6ab89511c9a251c4708a972b0645e459bc321020e00a459b935924e125466ab8af712a12cde3928b2b81b2482257bcc1314633a9c00549ef9d4e327a04ac3ad0062363c04a8d5713de4314a5c8af693df355c31c8a31228e27ba57bcdbf0e7236f2518c60d101228c43fa94630ece002c2868ae324ae367a518c639146221a4abe800a9463355c1068639146209040058321260e3bcc0a388b706964eca518c50d001527be1f78cfd0e7233ea2c6c809067e13941f182cb1cd502566c78031075a355c4cc860d012a45d44ae858d1926393410686390a1a4c1c0a38ae304820de41308e4713891636417860d0352425c87c896f0c8227bc6db851315c654cc6cf40959a5e34ac84b90f912de55646df858d0b8e07bc6bb873b0a5a367c7088094940303644414497892e45346fe43ad8062363c1d683d11aba06c45008a31067e39343c695050cfe28f61d782c90fe200ac0c5865e9463280497f4a2f87ea3342505c73b250928062258cc093f7140401449b587ea33da1d6cdff136a304c1d68d2a938b203c92b94f311ad) (ReplayFast.packedGroup 6 0x3e9414e8e82924b0b8ca0c82e68eab1d54014486d8ece00a4436469fa20e1a7a48bc3bd2639243e0bd932091d70c7c72984bc912b0fcc9ca8cd08fbf1b5c3c047b78a9229c23d7c51f0efd1b0e2a395108443088436186bf84220fcc6de896719811a3620187ae8c8b1e9c32787a489e71edc4cc42119b6e13cc10880090c8a054c60946459aae19143ef8d2a8c8b1a346ab42118012355c2798db100620844695860d0a3e19044b790f9212e304c37786bf1b7e383c32246bf952e267c5718d9f018a55ac322ccc11d4e36f2108c4f31b6218340048d570062147c320897b114225bc44a8869042233345718645213108466df80091aae304c1088599080a1cec0728cc126a61afc7df489587de431467c488f909e42c4a1388f690ff0d1c84a47f9900621aa279c4f31b6d19767108cc889e713cc3db82210cba304c3efc1f3211e43e448c8401230231aa3c2c8150f091976695822109e61b0c40a845f07de19723c2c6bb1d4e03ba361cb550d8608842798db109b225bc87c90970ff11b0e1108d2b0d1b0fbc660865da34a33e231ed095029516ce0f994288b4b3b0c4dd82fd08fd13ce4cc822084f71424985426d8a7a1d9c71185b711ad08860048d5681db0c7c3c240b5a34a117a04cc0ed010a09b449c401d89621bfa004cbb9003a00246ff8c12803b08842798d8f003a026405a83550c7a2b8a110c099016a16cc00440b5844213cc6c78009003a026413d80b515c6162c95f896f21f219746df83f5126902d62798d8f0012007404c827b1bfe02d495f85a50a324e144b790f90d1908862798d8f0012007404c822115c609ec2c5896f21f24afc346cb450cb909ee1e881b104f62b8c06285212ada059c97f833f0cbe19663f883ae84f748941e88639025b08cc3ef4099801237fc60984f3003a04b46c7809915c609ec0da858b12de43e43468dbe84f7002409683d11aba06c466090bb260e0c7415f85f30696052c5268b8e813300742798009025a08cc6c7861706464e2c1e880990c8225bc87c868d0cb10266283851f04f602646ce463d8b1625bc69592150cb109ee28f85191ae904b697f801d04f62b8c09684f31b1e18e400483d3018a218431e465d9b824a64696463d89e6108c18e86c2825b00246ff8c13003a18e42798d8f04f62b8c29080c52ada059c2c5896f13a618f40048e4d07a625c409681a90ada039443f8cd1127a363c57180c50c2e197243fc76326b20afc18e8bf7260e0c1c1a387670eba00a4344883984ce1c4677182e28cbb363c659917b0ece223a096c6391b1e1484062956d02ce162c4b789d326b2203c30b8a191a3e27143b385a90b7616dc64981eb114a48fc096463d8012007431c90c5117d09ee13d84f300120074119863d0c722184793463d901e124c66082bf21720f8c101834f0cde4edca9d8ef129cd09ee5988008803b00246ff84f31b1e007413d8e0906aa06d46078ae31b6a18f467a865d1a520d6e0d49299080e1fb45c588c506b60d8c495465d801209ec2d9801c8c7b007413d800910b618f213dc01d001209ec11b885f1faa22542f885f30aa62b8c2798d8f018a42e49b5427b803a292400442218926002200ec009003a38246d8414b844242b200ec009003a052c13d83d3001213cc6de89b51bfe363c30b87070cb909ee0048dff003a052c13d8df51b7a00246ff871115ee3042388c4f31b1e1c1c9d087108cbb36fc6098d2b0cba33e239ad36505c51c466c78ae30e6a5672361c71119a109ee11b8c0f149636ca0a5c01d001213cc6c7814b04f6251c42b86552162109c178934284f747646d8414b9bfe08dc1198daf181e36cc57187070a4610f46cd8cbd0ec61d9c15f831d29660c0a00ec27b0d8620e44308009100e380c2ea8b25008a06641e8814b003a4e849f084790be920e688980088d8709ec00483d109e6363c11b82331b66218457180c517ee1c4213dc009226a43144a3414b87a237d204cc09927f9044e1e8827a80132ee400481130462052a2f1c1f3214916965ab8c0488771c7c36e87ac8227044c0a542d7902a259c22f414b829621fc00441138012052c42f81130eb24f9c192853b0f524b5c35095a529424a12089c1130be217cc85c95a4822700240a5885f1d8a13cc6c782d715c6031447580a11cd2044c058933f0211044e004814b10be3b142798d8f15c603141928113057e452c1f18307060223ac05083a127fe39a4008c01129d5044e19280df1dae3bfc08981111e1246b473442d78296002442f823923c1052e27982d7029600241188917087608c447185b90b564c6cac8855b122e080497290b9057e4e8418e85f107c61784329836f0ab20b841718deb1b1255c221dcae31b1e1cd406f845f22f639e216bd57302970b5c004814b10ba187c279880910522c3c5a988270d5210eca1f443d818a185c25389d31c8110ee2798d8f0012217430f85a5121e2b8c58d83130a46031440488290e0210f4a2d8b4f13a6178a16bc14b00122174404861f1052209c35484f3287e363c16b8ae3018a06d421d8c111b7631a403f8a9f1b3a516c0508ebb1cd2101c06f82df238e34cc74e8e7b124a0da467b443b801221742798d8f15c60314404861f10521c040da86170a4610f4a2d843b182e302c5e984a70e860c4c4ca84c4887b002442e8ae31012187c414882709e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13963a380ef133e0fb6845896f0dde17041f991791a6a386c3338b29183907be2f5838481df0fcc6e28cc50e8e46947538d3118321ae484b90f9123203bc57391a51a6254bc63740ef998a469469883f31b8a3a9c60c9097118a240c4e28b5d1c9a06a43a387ed0d720afc5278a51063e2eec63783bd073a09dc0f7400d83720e341a8840d067e46948ac82012726459c27280ef00520f3c72691031aba49cc17c82f305fe062c81183ed2052412c89186f321a6011c345800d1fdd1d1e04e8747234a334a3a3c09d1b8e34dc66983f31b9a422c4b790f9212e3a9c60f4669812a033a0bcc723262d03ae8458971127a184c283874701d619a40bc820923a210fc85f41ef860a1cec0f74bbb81ee4cd472982651db907e639281f88d73100c2028bf4867b0e4c21a86b900510936104913682b31c044f3409b8c5a17142b0959f0346026c1df87ed08060cf445788b111fa2564217869b219e1bbc863839d049a05641cc4b9d8e8a1d1c89f49e99852199a4f3c2bf04ca0b8a31ed30704aa18f241ec7ed03dd11cea56804b004203720acc6c102b10ec6404862508e6220c01581011c4d0ebe0d683af07620d0414089788fcf422c4bd892312e224f44b786ef07de184c3f684030cce460441d93030bca20043ff89e713d22f3c39d873f17a2147c33480fd04125084260843917991ece3f6874303dd045e0e1811729751c3e30e8f10891b148c2e180830dae10e49c8918f09191bc628b87430e1e1ef22f5d09307050cee29787e682b31ecc2e2862d0c2615845f187c91002267441e81830de20cec0ac85ea96b3034406c91e724e52d5e30e82e909c613842a086d896ab1bbc9144669a11625c486385c10cd12ca63fd8b1a8cd30fdc33481c89637080485c48f7820e501a475c549291121168d28f028137171404d48438622408a31ec31f057e080407d8a9722ce427c18083e9060e06dc47586cf21a502761f78843013a284c50b863d109e187c6438a3f0e52165a421c3ef108a02745f581f319fe23dc5558843101e184c58d91751a052c6e4ab896f21f2423c66e8a538fea518c3b38a41a4ae33c247bc3ef108a02745f581f311ee210c407856f22ea340c845896f12ea43e44cb908f19ba48e461d873b0ece0c4467885130efe1c0464390bb260e0afc18f85f3029523de04e8a489093119c282894323b521161f7809d10863a9c643484387de18f604e83f31a0d120e4298844813b0274862863d16523c0c4218483143a288444748439006374c52a8a53111d120e31e8b29109e027424185d5140608ac11a8f032afa200c30f88290e0223dc3ec8503102a2d5418a88431636425c0d48401263a231c5c583b5113a265c0b393910efe01e439d81eb0b762122421c7011812290452190971086231c39d935c96ab271c4e4859696532ca45a9c3f31a692d3e1888c4496532ca431e944b013a054c1f98c1d1b922c9420090f912322d168c08c768e331cac38c4b299e0618f2538c315153921fe21c8c068dbf1f4c46d463d94e21b7c30983f30c7a0c3443f85c10c7e25bc87c8b25901e1d8ca379307057e4d641a383e90c022c6c84b8a21122e34d258dc80f057e0fa43009307068e4d64a37876313e6307448bd0951056509c87e487f9a62306448b8c6e8c7b0fcc53886df0c2615bc43f85c10c7e25bc87c876328de4c1c15f9359068e2c6c84b8a210c7a34d258dc9f30c7a307243fca4f14a237143b1946f260e0afc43f814a95ef52cc9424a718dbe184c66285c10c7e26464b790f90f07325c84b8bde8eab1e0c3aa89908dbf4e54005c3f3081a002c66840efa9fe2a7205ac40d10d642c40d686df2421027605a80ef013a473450cc3f314e102d61f980ef016a02721abc31506ae31d2077ca1901de2ce40bd840d07ae4a0c2b78197013a2c3c57b8b60961f15bc40a87c724a903be50c92830ade065c20683d702e6027407783f3081e2bde4278f62953f0fbc66e4a7187de341a50cca19013a272c4e6888f149b0fcc5b04a1981de027450c8a21143a223c1f9840e94334bcc4f989f1111e26ee1f98c1c81df027435d939507e603ba207cc1d25e634d204ec40f28f20272207c9bb081e2c4459d84010d0126ee20789ba938b271469849bb813a51e4484c1730ade403c50c91b713762422525c6ab09391e0e4078782881f0274206917517b102764ca840f0ede24e404e8a4987de33fa49cc3ef17d51dbe1f78b38881f103c3fa840d0ff21dbc178878c8edf10344ca823f0ede0ed445b476f881e26548d28938881f10344ca823f143225cc47e8a4b149a0c34207876f07e62922526c40d132a08fca4e4a4b881a15bc0cb928307ae2ca40bd8f30949337145b0809d1839103e20786808edf1dbc49c4a198ade422c8058b5d138b4bcc60c476fa6b21d8c85d930728de07c41a3876f1622527c59d476fa36e1dbc4b187c114a2500a340c56f201e1a040b991b713764b6c4b18c188d032d745888681167526ee1df8d31013a2fe249ccbdf165e067c49c49b5805200aa4cfc40d00150cf63098e99067a39ba4ccc17316710d3e84f834e932b10344a38245137610344a382450dbe4ca23d0c7f50f41251e07d840d128e3a9c5ec4947928e1034005886a8ff321243fc884a9087210c38b8ec8928f123c2dd9210927333144b18b2e887b142c21e49359f06) (ReplayFast.packedGroup 6 0x16ac5ec86230b324d149b38ea48b33188c100883f0ace1f6c2cc94688c4f4a44441862691a308d4a1648b981fa0c1244ec2bf124921168c58e64908704ac99a818d03d520ee15f8af690630a0c502482d8a0a480a3d7c3f50f5d13ee21984fa8fcf063453147b187c64c041f447af99b6308c68047a7a4723574436474791b61cfe43688d68e1f0abc79b46f9833e5632379c31504ff100c13f46c3877e1e7402e45a184020b34939444d830e063493843a78a0e1134986416d889e161a0b4c4032495017626c897311fa25bc37790cf0b921fb420183bf03460e9c0b6839d0cce502c1cc81c702d201722ccc8d1012a456a243c567295e1be2226d2610c81110627d8028887f469c4d243e5889a161a117c7070f5d05b61df9310815b154ca35409d8b861414243409b94d64014588405b87de016c117809d01360fcc68380ad1e06259c68188ff19e20c545098a17080a07cc085856f217618040b68a6719d603144b280e52166339c2468c3a82db180415f872d252228045ab409b8136016c2cc8ea71271039e40a831508be3a9c4b38c1a8137286402dc09b015a08bc04e8f03080a07cc2b791a50882187c40489670d86016c50e8a211a6623fc6918c4501ce34640628523091a259468980e50996516c85b8e131c1a42b2073c1470b421f643e9882c80b71b0c309809b015a08bc04e8f030882259c20281f30ade1fb441e921503524c7439d8919112e22e449d83e5077a030c2f288010ffe31d44fe89f90de61cfc2d08c5f018a148c8a993912132130421f816d00b6039c8e846c3815a08bc781844112ce0d5e08583568883026c056822f013a0fcc78191a5080a34d490a80eb923254bc63b409b815a2114056809b02a60fcc60e8441045e042c04e86130ade2fe43f6859912ce306c18a8bd701d60ef448c891b123e3264377893d113a3034333883b0bca1cec2d08c09018a148c24684c12722514460345a1828e1cb429687d90e1d166678180ac888302b404d8153013a100c4228bf8881f1874361409b86a2026c20780ad045e0fcc7818b6112ce2d7c2068315234a2cec82b931c881f027420281f3045e184c0b986b7033e4bb41f98b8b1186231415d90c711fa030c73789ad0d36110449691410f921ec43f5956e81370fcc0568f0306a202748d2809b081e3a9c5fc409b96c2026c69a440f813a02b404d8785162108be207822f0a7b0fbc555422f881e02740568613045e17549da82350b320fbc1f98f0319d6341c4b3861f1a06461c3298ce70a0614f421c8cf1279e1d0c49d9361129d1666056823507de23845f5422f881e0274056856f081a065c2cc83ef167208bc5f5835f26b508beac49089045d16660bd8998881f103c2cc8a6b015a3c0c1f98aed12ce2bac04e8153234a2a143408ab5242a24648c08a8e8b33103c0568f0306a2027404d91a51569103e0568f0307e6166420780ad046a175404e91a5057e16842a989670ca634d463b85f10be60ef41f58333125116868d280ad046a0c7c2d0831b188a34d4699861f230e1b9c94b8d128b4302b411a93b50baa0274202862d0fda20f490a81a912321b9430f91870ca614f43798d951b5236042e185a08de71d0c8c08c648dcb2d146e4440f87e602b47818599041a02b48d286e512ce103c5b046e5a34a027420686e51676415c9ad46e5813a10141a8809b242a2d7c48c9181163d166604e80ad0dca175411a8599152e08d418f8c1d1836187c5eb918706221b9c8718fa48dcb0d4405686bb234a2c4404d8bf88ccb00a499a45998aa653243298e6d1839026e1f9809a813b02740568f0307e637344b38dcb0b32307c1f78d090c3e19945b186e515de0c540f991a51a6e527c1de8c788dcb461c6c282351b960c7c63c86e70d730c4494b4665813a4bcc8d28d368bd31d6419d4599815a02741f98f031d4e3732117c22f2b120f5c79840ad815a027420685e907de0fcc67f8c871a0e422c15f8ea712de2fac20286650b321cec072830706420c7c43491848d17337470d8bea8c0733748448b3b0bd73c748b345e9815a0274272c3ef1a110fb62f98603279103be5ef9579165d02b605680cda34a002a056c0ad076a13943a380ef07da2024845897b12463a9c15f8681082e0c3406687231de60df41b790ad0be60f7a066c7470d0203bc1f6908b12f6248c2e0809d081a21a48e9831b1c360334075431b969e34ca066c5c107e6386c34540ad8bd613943a380ef07da2024845897b124625bc87c85c1081a3a9c15f8681015a1c8c19089e7262e0304066824101d6199494a90c10e7606740b381e503d24fdca0740eb97f22a14a978bd6819b0c8415f83ed0e460b8c127931701823a9c3408e4d211625c415d896f0dde43e42e083f306a2143406685e903e6199470d859906364a54860873b1442287c50d8d1901ca20043ff81a7034a059c86b80eb24ce25a469145e9819a0c8415f82e304ce093c06089e70d02393430989f317f22eec72990d70fda199c0d7883b0bd21cec105830502ce0a142b481e50dca04ec3d340ad8e8e1a0407783ed013a103443491d3230a1a04845896f0dde43e42e0810b063e1ae40f986651c36166418d9295106234cc0d39303015a210c62246b987e62fe4345c7e718351a06201840517f117ae272874701de0fb475387470d02242420184051619)) (q (ReplayFast.packedGroup 6 0x33e0658d96819b01740668a5f01de169205fc18f0ba239340d89117079e19a406781eb108615a472182c9026602fa077c05d218a033401b87570ec60ea4190883a819b003402e803700b636c46098dbf006218348628d2b212e43e401cc96f096e10ac320858b0b8e141c5718d772036367a006c05d007203bc4178125081a297c4328a970ba206b401b800d1caa0ea49ac80cc8753017452f9178824b016c27940ef80ba016c1f980ef1b7e297c6e640ef840200dc40782cd0eaa2252066c18f0ba2159c10081ad1c9a46941909307057e23dc939946f068e533c80883a90525017601b812500ba03345ae8b1116c61ce420286c30ede016c11086230fb642b43918b2e819b017406680ef07ae55e449c43d7949203be066805d00b6088401b83d72af20fcc0778c1d0e4620248aa43d780b6088401b83f31b8a188c1eb40cd80ba04946e38c1f0df201740928c1f1b8e460c20080cd1a6d017602e8a4d090b3a9c597405d80ba06e4206916680bb01742cc805b04421c1440482010c4610348b385ab033a06dc0d982cd2b1a12143ed90870322233a2ccc05b0442188c01b83ef19fe0f5e3ed90ad0e46331202ec12507ae10348b3819d2b1a0fcc6e6805d1a690cf6338868306791216092840d1a1201743014125824a51e401b415796c20efc69a4125824a016c1108037090a0fbc1f981570d8621344018ea30c7a2ce20abc3f302ae16849ac87550c791216242840d0b311b9655a840115091b0e5b091831839121602d8221081a12122d0cd35080230720abcb3b08022c42092c05b0442293c528803707e6371405ac84d22c9026e02d821107de0fcc6818a5f1b9100de05a805b0422026c01b8dc31b96049460d87391b92297c4844125806e332c75383f31b9100de02d8211013602d42068869024a168401b815704823efc27284051271055e27283ef17d6321c202831f207204f61888c3a806f06c42e881bf00b610340c79117079e09040f5813d02660d441c691a5067e224c7ac90291dfe00dc0ab45a1824a103405a88690b422924272860d07de286466e8beb190e5504abe851f19d5168609280b50136016c1088a5f0662183402d821114be0fcc60e8dcd1a6a48ec43886e4875b2fe439c8d348663371c6988c1918463712126c433086a27ea092c05b0422026c05a840d10d209341d68ccd035a174447b80290d8604940b2933b1432188c753880914e2168453194cf1ace0cc4822412591ee00a40d6818d030e049440485a08d8723dc0149407081a21a45278dc715ce369c22683150e86145c99d86c320e90eb6666800c849b1e0c04d80b5081a0eb4524805b042217440d686371caa21a41008a97280e23dc753880901ca29c4166844d2676325c30688df0a5609347b348df95de2b84201851320d51e0e1d68a18824b501c470844d03ae0954127941d024a284a1d6c09b00b6084405a8a5f07ae2a5ca0388f701ca2d4c1f98dcd15da0eb46d544f1835a089c84640b589e2242402d82110f0602d4278809b0c46203c2e8891b11be233c2c187d1086224b40d8951a925b0fbc3e88763101e424416587b09237188c2e8891b03621fd46f194cd0e7e1f5ca5790ac9237061c0c686230c6a159c52483ef26b2387c5f58a1719ba321c0159097260e43e4716896f08de37a4673490987de340a3c1c4f1143102d64078201059a026c0d692110c6a016c10885d10ace23dc3b18029089a02d431188df0c0a233c72b87d1244102d605a809a8d870bdc82244f18136103402d821114be21ac0c785d113ba42c43f7917926b251bc808886c87af0fcc6e2409b881a026c43483d709e21b0c3b783d70136103443484f10d8624e4abc86f98df23422361c05b04223814526835109b225bc87c86c3234a45e2361c6c32af2425c69b46c397f2017460f44f19212026e04d876f013613c41eb863d22c60f5c278809b0c7a518c3b380290fea1d8c206805b042221ac3118de30d864c1c12a90950e7e1f5c85646c3990e1be45ef463d89b225bc87c91b72b1a2fac84b8cdc813713c430683d7013618f45888a6b16be255c4b790f9212e2cec8d28b2e8c7b13c4407840d07ae136431e896f228a43e448d83f31649026e278880f081a0f5c11f810b0d8621ac8a28fbf0f06246c04d84011675246e4c884d88f070c7ca5f46c38ec6203c02d82110dbe45549ac863d139a4254597463d89b225bc87c80cd102a2c943c144f1881a0f5c11f8c190ec6203c02d82110c7a13c4524463d881a21ac8a28fbf080234c2278ca4f14a2203c36f9155212a33121ebc40d132a21a41eb8245041a016c10891670af64ca40ce80e5020e242431e958d09e23a9c7dd463d81362d8c5af8b3b075a2d42278c4f11b96017469944f189b225bc37789430c7a34dc55a8d231a4213c231ec05d0b4b0fcc6e64599848a16921ebc40d123616644a38869081a437c8b3908907ae180c0ce905908062d8cac68d08890b437c24245998b32103431e805b042221a4702463d881a1b0c86f8a210c7a325a361c40d0b32246c8b3819d149a10343618a5b0c7a334a48fd09522a916662cc840d00b6084471b84848b3310345ec44858402203c166916717b212142cc491b9236437c698491b949e294402d8211081a0e342cc890980b60844206886907e60fbc6e28e0519fd16668b381b3036e) (q (ReplayFast.packedGroup 6 0x425c87c80ea811f017c5a9400b811e002c0068ea71e05023e005808f02c9033e1a291d6819b4d24954408f8d760032005c00d081a002c04780cf14be036c29e408f8016017c006808f019a036c55a8a8515da308c57740db846a2e52066c00b28960032047c00b00be003420688c910a628641f98f031a6a307452b8a5915da16840ab8dcd063e0afc41e81f3245a24a453f873b0ff60ccc13b94c307d5002e00685cd00be002c06d808f14be0334077853d11a208d46ef84e5153e03ce1f792f5107903be52f800d0c36173402f8a8517f2306c4688235230e30346ef8c0702d21392047c0db001600342e6805f081a27041f7808f15562b7455a86e5138e2a1411d8809111e1f6c30b909703e6038c8aa8aef1bda230c2818701245a10dc49e9474811f003400580db1e0617344e0861b081a0c7c07987db298e03bc6f68167032206240c381f3044e100484b88c30576095c10580c1098e4cd418f84c7057e51042a78edd06ea0f7c0a4808f1105095e0f985db0c2e48b46cc422783e6017c2068b3b1a6e46dc340905706360ada0c3c437063e017c0068c0913e22fe460d8c1f0c2e4cd420187ed10120afc85694410e02061c6069421164e1d94300909507d61eec3df41878a12129c9818941097d03ce0068f03063e0fbc2e689c100be1034844893919ba284c68182bf0802425c46589bd1c5e13943f68a7f107a4c0c13b873b117233c206dc0db02ca003430d82351e06286418f930722c20dcc45b40db80be0fcc69a8c1d1b92055c98e831118ed002e00680db00164ed452f853c8017036c00685cd00be1034079800b156a2a14575823b15de20f4886874315c1002e286800a81b7036c0b2c3f315d9036e206800d0b9a1edc43180db0ec628647819359260e0d1c076405f80be016c35f800c81eb0644531405f80be059471b80f482cb003402f8785143104f612b8000824b20cc498409b820e1d6429d933880bf0494006861b027a05940c381b107de3c0c04d9359057e46941f18a1900be2aac50b834b101242ec47f860119e23b6c84a90ad0fae328c848418782ca07cc09e8125001a10341f983ef1e06469459c8d0700be2aac681819f080a0c541af82b682cb00341f78f03234a2faa09ec0bf01eb03d40064127830e0592092c125001a186c0938235230e445c37383ef1e06026c61d8ce7063e1ae2093c125001a0fbc78191a514322ce45f58d0300be067c0f98405024e04f415b4127a34a10341af4125801a154c4d3885901eb0fcc22f91a5143103ce6ef884f0f6e08ea077c7db1bda531c0c8861f109e179c32e929c819f216446440bf801a259c781405f801a0fbc8e68d0880bb0c840934037a0221a22018c6330fee5392006c05f00ba03cc0d88031001a00dc20681250216090405f80cf01de188c81f80f5080a089c14583210e4642ec05993168517042c65680df1dc9089e0d88623207e28e41138cb714120a2a07ac05f01e90a2e3ac871d04060ec205fc0bf00be0494079803728f20034272954f1271089e3908321057e07fe4928146824b03cc018800d006e02fc06781ff064e0494113828b1012378c1f79359196a285c6788c8701fa0afca7a428b806e03cca3c805f00ba00c42e8840d10ca0a2c60687391b550a2e19380fd0a7e47d43ac84b10bde4d4c7e687370f51089e11381ff801a14f2092c4e7005202fc30680f300ba00c42e8800d006e0c9c11383ef14324d646758c870c460afc0ff90bb0e460a040928882844f003401b83ef03f2321a0ffd28529a61cec07283a680bf080402e88f700be0fcc6d590bb196d017e079803722b2039406781ff00ba23dc00680310c1a089c1728029040211340b29055005a06fc02d85150c8225bc4b8897b128624f4450828b018a32ac253944f1bf2515408d84c5061e1a5c2218ff100bd0a2e02e800d006203cc0ff860d044e033c8ac80e5006e23dc172828b01990b96522860d0a2a19044b795610e763fa41908a08851723dc014915904021744226816514c64152113c8f7005245640728ccd040218dc0d885d10ace271c570844d02ca41545318add0a0e19044b7894328da37e42328ad50b7a113c04b948f0fe2161c24f86230c8507fe10083f31b8a42ec6624125a66e4d7c17240f3819e0494079800d14922a7c29e83ef0c1a1a045f5868b107a550470885c70e7614846788ce70a5a0332092c125001a337464b8ea707e234d2092c0bf019e0174079800d11ee0494753916a824b0fbc6838aab19e2150c70740f3801a2a7c079800d14921834067803100ba00dc07a92c92a820fbc2e38a1319ce406c4c68cf10a0e033207ac00d127103ce067882f00ba00c42e8800d081a18dc0d68201044e07fc2788e5501ea4dd40c3802b07de284a077c00d1431033e00684e5006e00348ba8a18819b0fbc67540bf801a292201cc4a7105900c6006805b12b9003602e840d001a0334417803114be063c01c8241222e0cc430683ad13761ce4964954115da171c29080cf1b0500e602e8031031e174401b80390362445c1e78d5d03d602fc095828a80730334417805d0062297c0068e4d006e0cc430683ad075207e401c8739259220f4aa08a5914ae365c2e3873b0a062eec2838d8321b636aa01cc05d14be26ea018c0cd001a00dc02d8db1182600c4306803901e634aa01cd2150071) (ReplayFast.packedGroup 6 0x256423d81c2906f101441b47b78e4a035c2a587b6906f246443890f90dde17742ed8836847f08fc7df491f968223dc6a8491b8ece432248bc5c127ad242604285250dae2b5a12cc25926f11f2e2b385d1031e05b43e548b5831e183a0b6c5cf02d918be9e988b48c431f741f2c5cf07c9183e3109498897f18bc5dc8b03176a2eac2b0860f0b8a067c21c84be877b2e7c1de8b7c91ff16dc2d48a3091c30f3c0d8818b012e07aa424c8491275237e46f810d01062be21a7d159069d130e062870709851eb6861845b0f5912fe25384670a0a256449d84be905b170c416408f811e39a246fc1bf00fe043230cc56f001605cc30c48d188ce2554a2c8eb90b3e26e48f2422184422ee2466cbc30016358a18bc00b062d23265db800b1aa5231e601800b16dd18566538c8d18463342308c6110c2922e66868c231ac90c6628b8318916f06a4951489d863e4cd40a648959502002c53648939576002c53a46df8dbe3022447c3c11a19115e06c8456911b3a0c7d282a91ed9128e98d84a290ff177c68640d58a92035243dc76310751b7e60686df2371210e3e08151185920fe28b8594895f12bc068840e905b183c97c481f8c5a1fb49198e0e8c2b18546c742578442095a406cac51a8214746a44805900a01fc0418b46900b2b540428a6a8fe32eac0428b028fcf147c55e47c7833e17248f946f9820e155a220cd61086b002c5e044339ae235f46c885051b49078e0058bbe83bb359c37c41d3886610d4220406b80d2074c1e881e3282900ce0ee88cd0065019e033806a8f7f17cc5ee46198c322cd23dbc5f324f51cf63649034826b1a0c21a886d0e79010e09a804323311e162948d6883c307840e785bc8f07035c2aa476f8d4e450a3aad1e70449138e19d85a71c150156026805509c501c6084807100db01b408445378a6e00a4a8a473d886627ea39bc7370e7314846b547378e6e147c569473795b6149456547218d56491a266c72f278a292a044c089099a44e2086ca6f15e602045ba40c7814e0434063427384e60b8a382c04327951be670a8d6f0a36361a379c51b15b11bc68fd80fd0eb225a42f785a713611b965308b3d01062c6236fcc0910fe304a361cbc10e862ed22c8c4391aad10fe0c9859127c509be137843f11191afe3fb8b5a8d731f1c5b0469782be4dda345c8c71d7209ea340ce531db9150e18f94d30506150a334c6830f61039e2e880e68cbb0f4411983290841039e07388ce8c87101c91640b78ace02da13dc74304f518f63158743254639242cf8eb9137248a2309c6131512021455d4613810201fc625460590be3b122efc50f0b961fb43a184670bbd180e3f8834b234115066a485411a81179e11884268bcb0b0c17445b584ee282a2d9d34f124916963e38dcc8b4335843838d4883fb1f5ca5e41b3836607f44bb4599857e1ec22a7c76310120afc48b4543857e4c1c85d834b212a24944b543ed87da42ea29ec723113a50aa279c1db03ae4eb2278c6df0ec6189484d90ad284e0ec4a2f43419d4e30aa0c2c1850682475a272c20124e513069838347057e0c84149871f13cd12ce06f8621270112c694e82ea893f1a943704037901a17c46e785d1031e00da22ec743128911565898b0a889f216429d895a844741bc22e8f0880cb088c54d8064889b28fc9ac9094829b21ec0a640ef81de3252221c22b0baa110a067c31f019d110e30e8c9510c63d72215d06d20ce193c7de43f3a316247a1f7c5cd0c364cdc06e8fd919750f5e2038a7e878b201425943b1902651f21d6c10707890ea642a959886bf103482b433d8a16274a18dc43306790c5611b8fd485cb0ddc9df428b8c2639ba12bc0091749089e2e887e6841715bc7e141aba6b248fa0c3d1a50e7905a618f921a82cb4d6487d415788f22eba08fc5b5035503d62e38e5e81e72a5495a8111103d03be19087250c89039e3dc8f32816f02dca4840cfa60e0afc1a28bbb060d033601f8292817f0c84942408f821e39c202fc1b11dcd016e3b1873f0d1216ec16581eb001b0dcc1f1400b80b6003435f80cf019a023c005810b001a0fbc78180bf1d4e03bc02f8a5f19d6299c6848beb0c2e031420181f3035248549168b8b127617940b394390981017e077808f001a3c0c75380bf07de033c06688090016042c30d840d04761b1c02f87db298e45546f6816703221c0494e8e2b01e6100c0738b8b1b2a362c18a86f081cf039c60d86f1181903ce60f8d991b962d8cad58dac80bf002c02f840d1a0624e484485b281df023c0068f031d4e02fc1f780cd00be33745fc8a5f044d033e006808f0b9a32e406688090c36159c02f83ef1e061cb47538df122aa2fac2728cdd142603cc255852f0c4e115426d40cd811e202400685cd109e43cc7028763091e42c43f7875d023d023e066808f001a186c20683f31e06286406780ef035a08ac7ae818f207e038c431854d27d503be02f8d351b9a2d840ab81a30fda100c58d93070ff60ccc4f440cf8402186c2b3883f28d10336047800b001a017c1f98f03143234d40a980cd16362d840678dcd0ff61bcc6e440eb8fba51fa066c2010c36203c5f082cd0199036e04085110241033e39282bf260e0c843c982e306ea0542066c1530402186c2e685670c62203c066860501ea12bc8f392730312033a047c08f0016017c1f98c1d0b42)))) (q (q (ReplayFast.packedGroup 6 0x3fa40e08c8683ef4564072939303720c6c10081f71902283c39d81c083a713644b7800b0012065c0e981730e620afc6788a11142a1f143e185152ac21d145ce88ed122a41fc2048f50885b02bc0528aaa84c70fd431c826310c202941ec82b597ee321a131c2b5036602948ac939301ca10b46828263187d10b626c896f058b340c22e8cf0856b0fd410081b309b225bc37780af014a2ab455487fd15220afc15a8aa30bc210b484f8107154d0ad68ac939301ca117455342ada8ba3372131c07f06263dba12fc2c50bc107de3fe8835142e284c67887e90e3a4b1c67590f1267a339a0d9c48503662d820e0c32522b2040c0dc8b1b057e02fc2f8881107c60a0c1a48a0512f224949b182e283670fd40528b388237183431c8009201e1ae42bb40af82361724057800b09b225cc47e90df02de01f41fa89ef1a1d05be052800b19c5046e057800b13de002c0528b3507ea2d0a057ca37045a029419183d9084102960b78ea702de4e540e084d912e623f42e4816f023618e400584b1048a15ec0579167063606cc58d82bf26524c1c19093590b5606740db84a3166e204408382650982279c50282e10d92048c9b4825f0c26155c0528e8b038e3a0c1568c4c815f18e408d84b1048a070426c8971097625bc0b783510c1a18a400588671c3206cc58d82bf26524d643fd8f990bde00b41328f7f04c60ad40fb80af1261098e47388e9220a0ae413183f90d321a7440d44b1840205bc08d863922ce2a3407d831f057e06dca6993ff060d0eb64c284b086fb0f3c4b541c18236002c5a0416f8016327c08dc11b0c721d04195831b01e2070442d915102de1c8c9758b850fa60dfc1be837325be4b748eb825305862d641c9918928be1ea436495150df20c220e0c11b0e82070432c80f10c1a46941d6465983822d82078c9d101e10d0e1a1865881e30c6c195822d01e2223a1d6cd3518ee2bb494f85030a2a0eb46d541c1923a1d04983946f057e046c192820125f60e3c95f84d912e623f40e0884518f22bbca2e8d36838313644b988fd076a0dcc1b8836f05c60b84532800902e64c444a081c0908b247426c897311fa25bc4a185c90e824c1c1a283331636204415f811b064a080423e92fb071e0c6c9ac88150c6e452c210884512ca25a441d9285060e259c368800501ca2cdc083821b26f230946328c5f007231724b4c787288e0e4a4b3c2bf0c6e20ec94283070da200140728b37020e086c6128d191a4600e4689496592e623f44b790cf151e2ad41e081a30fda071c1cd898f100a0a54a8a902e908b13644b988fd0b92080497d838f001221140b9859f0fda070c4a0cc4500fe2ad248ec74116362044983946f057e046c1929359123a0dcc1b8836f05c60b8438087250e3e03045328b4d072600245438307020e2d4248ec20125f6046c1928a6b071e4afc5b192c5102a1d049838345114a18342108845123a162c3848b4d19aa2d1a48ed2c5163e29ac58d87fb057e18dc4b7897b0dde228441a873b10764a1418386d1000a039459b821b184a2d345a3880526792116983834516361fec15f838f26b20024845896f0dde20d439d883b060e3ec402585ee8e83080497d838f165e325c26c897311fa259454e455fa2121d020e9c00b001d03c625180fb01a609945b580f08237157c08d8201255634cc0e99395165a1e5626c897311fa25923a6c7dd1281157e2af93950235157e0e98b2f0f2a25cc47e838f0e99074e08d93951271046e31c891d0abe074c26c897311fa25a431c896712da074c48e855f18ea13644bd88a1128a01fc1e681b919520c7452a83cf12d6089407281071b52145408d80c1018a0bac6ca8267108925b62af8cca92cf24742af863903a613644b988fd10c2259c18e89d512d334cca2e8c7492cf13644b988fd071e34cc4b2d45d185524762af957315d5223e1168f268abf223c753855e911f223c31c81d309b225cc47e855f1c6e1d32447c55f1d4e24e22afc6390abd1e16284891c88670f244474033851e00ca0eec1dd0865031e0858784805f00bc0634179864205e2390c3211de51c160058ba288b31f5c22c412382461c1213aca5f04e91a1e26b872086371a1c18d41bd8a1606f24aecfe912d90f3e6ae8b8e875f0f3c1d740998b960262001c29100051236189848c92b70d445874157837e055a1d3c609074d255e7308e6285b30b6c16c49558c363d1a4a7d00d26f50ef600583bc928f117457049458f821f6c4704939aae62a72422c3cd0372357435f88448abf074c2af8939071e0c7415f930728de218421183b506e60dc41b782e105c62994004815502e61d849888313188924e61c7855f03a613644b988fd0e9b30aca2e8c968abf24e4577893903a6157c18e838f057e4c1ca37886108462ad41da837306e20dbc0d1896305c20b8c53280088bdf041c0149270809709941c5804b05c1157e49c81d309b225bc377800b071e080466889c315261ff43f6842d106a2a6439d81070e9a4b9499c909f242217bc2ff84ab001e06dc0b295290abd11f640992a683a72d7c242894481e3074c23e80f0928b21844a28b2f057e4c1c18e946f08460dcc1b8836f05c20b8c532800902aa1d841898b1e928b24e4535494183220e2a49cc323045a24b6430842691c31cc400448718bae238222cc459225111ee2b081730516) (q (ReplayFast.packedGroup 6 0x11a601c8bea88ab029c004803925c21cc422a42ab97de0fd461041f587a608f2053c0a7257e002423480a703ea0aac1e985c10516440c3c681b106860bb4211885b0982197a234c1f505890aae23d82c5257e1704145c2ab15dd07d605392bf065e07d41e9938883eb0024234908b12e623f44b882bb12de43e40f9832f0b824d640fa8b6314b605cc0cf94bb23ee1af40e180c101ca01e466981490f1e033a0fac00908d2422c4b988fd12e2431c15d896f21f207cc1aa832f0b82158430686291c36121469a8b3b0ffa05cc0cf828b297647dc49881c30182039425c807903ea3462242c00b114d11a62498397801200e44788468826b19c409a412d863a4c1c15f84e517ed029e053812d063a2a72096c12d014e2bbc258800921160e5c3b185c10c1a12141e98971218e102421184c1153a4c1c15f84e590760d1c41c886c8983059c86080c1153a4c1c15f837505c112c605382c4872f12142e0860d0c7243141cb8182890b11ec31c8039047a2ad43638a6b12c60ed49d08a9c88f718e401c8341847a201a19ac807030608f2096c0a70c72183400485c1105e0b148458971218e04b40c182ab9c362ad20c1c3d308120cfc36991030e9e46743c681b10b5e07bc17c82fb007e0bb4126842310c2163416592b128be42b2096c5c11c3600e431c823d100e2ad2053c493014e060c004812d066a0d041da908b12de433c2e082ab035247cc4b180e513962d8c4e68763165e4c1ca6980cf06660d1c13b873b0ece03b41cd8b510b362d3219ac0a7030600240968335068334cc0d48c7506822d7a19ac183025a002415581a9066a06d463c834116c50cd6096800903060aac1918421085a18e422e81a90b8247cc072800b08f627fc19a447b8682002c4e68335801e009c06794d3260e21049ff83470e7e4e94133833529cd0d061e089628557422c4ba899712e623f449b896f21f207cc2e085610c1a18a469b8b3b188a06d40b9819f0e6247dc69a917d102e070c484881901ca24c415582b11a261df425284eb1c62348a0c1c3cb079a440c3c682ed084618e43e688611f3625145b1412d892604b423d8008825b00e431c83cb0f1a0f346ae91030f9a10b414182cb13ea2184a2f8f9a814f04b42588493090a00242e08e1b1a660d44191908b12e623f44b890c7057625bc87c85c11c3607cc01c8629143e2cec8db8a1b02e61cc48fb94bb0516070c07281a1014e030401d869b00f205241a087eb0f92060c4ce43419436287c2b0800b075e256468985450a72346469183410f0912c62498009090a11ea251c039183912164178639079a440c6ae878d05f60f2c176842310c23e6c14182cb05f20934a2f43cb8466201a096c82f0012170431c800b102a21841e5812d03e6422c70d8971057610b41e98323125a003c983836f1dba0304a5d8b3a825b18e44178815025a11ee01c846997f22f5c8428b1088bb218421643cb879a0f2a22bc10502023912216c32308450cde47d833710e5102612a824f03dd04b61e9812c879710949d58422875f067c23d418383061f3c19bc33710f90d0623483f90ffe200448642c580722a12161c1591ac500e600580af167e00e20dec37906e6429a01cc0af001600e46b241858e56489c22b40a582f647a201cc0af001627bc4179359015e002c6b28341015e00e446680af001602940acc3f519c5029630680a5037e02bc005891f0a2a19044b8893d11ee00a4a0380e5035a393427282271a9203142539171193e1314186815880730d0405788cd014a00e42eb88f70052501c08180e5015e06b40df860d0016355c48f908b07ea145445688e512de25c46718d610e76250c49e8e4d030a139404b82c31a9203140de8c9f27f202fa161c00b058500e605788cd0c1a02bc00589170c7e25bc4a180a5280e03940df8d41123e0fd401c883f19c635241628d60868302bc052800b152e2b12162ce4d05872cdc64f42b3954a0fd4563418590e206140d683af0bde25e42db809129d10ab629587e684c714546a7424584aa45fa112c73505d507de31d85250dae25220e0cd8323d2365a0d9c047293505be46c914d00a24dfa05ed4b71e7502be6ff80a5814a02f4057908902de06cc31c85ea815f18e405e80af048a15ea0b7c16f017b07dc0d984d9017a17244b988fd00fa070440782012172325a0fbc1b309b2029405e81c11d8625cc47e842d055a319a0e9d0b9190d070610090a9017905c62d487ef056502f60e08ea7017a06cc26c897311fa17240b8807d192d05c60e08ea7085a06cc3ca80a518f602f60e08171040220241f4868f0af606cc31b800b017905c60e081b303a605c426c897311fa07dc1e5834083ef06cc26c896f22b20394057939315d6251c57740bd83ee4e4c05e9169001d07de42d92eb2b1e1f0431188e083a707040e9885b036613644b98937037202bc052832503ee1c8c3308b850f822494112873104a60b0c08382fd00121ea43d286fb0daa14dc6788ce721e22e1a0fbc0a5190d074e0d980a522b203949c984d912de0b1468441c18382074c0d9817109b202bc576897311fa0f2c63b41d38382029468341c187ea098c0e0842d0366029426c897311fa3374a2e8c3a838302942168d0922b203949c9857b071a0c6c19281b309b225ec450896f0dde02bc052820d03a607dc28a95610e76) (ReplayFast.packedGroup 6 0x6a48f980e519a60afc9838307068e25a2037c1c91a6e00242e0860d001e0f4c8a5863f12e207cc25d832526b239343fe8c97057e4c1c064834712d202fc183806f144200ac08080b11a461d44a2987251a31072601c807d183e0afc19283d300121704306800f0c7e25c425d893d00721ff406482bf064a0f4c8a59359260e0d1c4b48307017e01bc62984211c9a27cc0b2802b0bf604040588c0d0ea20b8428a883b27f20014380872529b60dd436886df03c2545a0d3d3591c9a0f4c0d8867f1479060e04980090b82060c86281a7039234cc0d491f301ca0b1466541c9801e00240f985c10c1a18fc4b882bb018625bc87c90c50016082c0e481a923e64a8c07281d3058b1d8c862880f0c6a0f4c5fb90b927420afc18e812d0bfa0c0418381d910820ffa0e9ccad13da32da0e4c52b039104b63b19359025907263b1882f1436325c50f81a5063a348c3b3883a834f060c01c8c1b01264314407800f001200e403e90b9063a07c41059307068e0afc3b1935913e630244be875d1075060e04983d30c720b140c189db199d060e04981c9058a18e4306803900121704007810b0c7e25c4863818307a610240f982bb018625bc87c800b0a56069c1058337035247cc95180e503a642f44ed8cb083a7039472683d3005239746c682bf260e0c740c08301068e0c1c0e986cf0e310cde64d8a2b145228b468e82bf260e0c740d283470516349a105c52b0b82183431f8971127a082a145c9ab0a59069e04981c9058a18e430680090b82003c31f8971218e060c1e9893d034e276c30a84c31961069e0e4800f00121704306863f12e2024c1e990c7081218e40c182c503e639340d38749035247cc4b790f925460a2c0728cd3057e4c1c18e8301068e0c1c367875f104625f2145c0e50c1a003c08580391ae6397415f831d060e1cec19b8c40834f003c295800903e61704306863f12e20aec061893d12de002c64d8a2b1452345c15f831d098634740c081a51a4e0a2c39d83371891069687c953f0bb24a8c254840b034e0694489420b818a1c1c77e820a866f0c4c0fb42c58c72183400485c1001e024c31f8971218e060c0e4896f128643e40f983d325921ff46998e4904160b144308bf70846323ca958c90858b024c0e480090b821834007863f12e2158431481f30ffa257c252896f21f2250c31c90c703064b246998e490a561bbc4bd88a112e624dc1e9886117ee30ac30a81c119210a2e15f928508ae0c1a105c5c10c1a18fc4b884bb018a1c1c49f907b1341074e17182e706ea0344853802a8393024c31c83d310c22fdc03e41c380de034408440c98316099406441c18106492208dc3132575045e2d88bf681930e2c4d182e2815721545fb40a782e6230c46282bb11fa045a049c0090b82003c049908b014a2ce430680090b8218e401c800f021608f4845880712de43e405281f3014e02ac59d81a90ec60c74951883b0ece2d42055c5c10129029e00485c1001e422c59780a592e623f44b882bb12de43e40f98173033e47dc9be94ba812700e4004839716164b84398408d847a4e8203ec03917bd003e004800f011a0b1403e809302f606d42e083f713920a2c3e083d103622a7413c837d2175024e004807d001e0b1477b932714d5023600780a7001243d4209807d814e003c555403b8d522492007c00900fa422c4b890c700760d54007890f1dee3344993809306aa197408d400f8076002403e80a70b82003c06492bf1a1100ee03e80090b82183401d808d02f60fdc77b87c1264e024c0da8809012a02ac9648cd3223a03e46cc80a51b0902ae64b911d01f234640528d12812b2cec9648b628127002477b93270b8205ec86080c107ee243c8458971218e183408d8a5714b234d46688233259206a419480f90b4a47cc0e0880f01ca42e404a81450406435a046c03b001201f405385c1038602ac119803b001201f405385c10c72072486083f701823cfc66e81a923e603949ac8323028a109c049808d10c2220c40781d2839302ac0b380a70fc608cc01d800900fa170450b8a131a0633740d08c3b0352203c8f980e50646321c85c80f90406339c0a686d7041502ae01d800900fa029c2e080ab038706d40d0cd090193386c66e40ab8076002403e80a708aa337419185c1035247cc07281f30e924304060860d211625c486381c907ee25cc47e896f0ac218a46838b39102e4c9c0e1895f072a01e425c83af029233ac2a28ce68077002403e80a7007606d49ac800f1dee4c9c5988b63139a2cbc5af854301ca03f44568b50801f2cc401d80a7167201f4004908b12de43e48fb80e5264e0ed405393590016285c6fa8543001d00ee598800900fa422c4b890c70076046c77b932680770e34004807d211625cc47e897112de43e405385c108aa43041fb8d070c1a431c2e081c9007610bc0f985610c521f0c40b8a111672257c0cf91f7097202ac0d080c9066e224222ac0a71332002203ec0a7007201f41aa8c1d07ea11a203ec0a70012115403e847b090a05ec01c8bdf01f2301c8f4850d1811121623d803907ea307223dc0a708d101f62e080390c1a11a431f897311fa2c4403e8bf888ab2cc401c8455036a307c00480a708aa11a40bd93590b8200e4306863f07ee25cc49b88fd13e62c4460d8bd71212301c5ef88a50a8638cc07288ad1819))) (q (ReplayFast.packedGroup 6 0xe411e81c903c22cbc31c800f003e00e411e81c903c20ed430687c7028a241c0728167140e18e401c823d001e529c06f80bd083603cc54e41e1914a0afc983946f063a0dcc1b8836f0b1224b446782e105c6013c40785a303a7135c05941c98c7200e400f823d00be4e840e98079165e18340e4814483a718e401c801f047a4e8402f8b2f2742072474292d91855072661583c1192d070e5918c23166506967e48f89052e3e8a0b6d359243103867c5800707c9007e00f83b5001e18340c180e1029f01e459781458b92067c8d8932e81c3003c00f818301c22cbc1da860d0b92067c997897311fa071c615808519490386007801f030606945979359026a203c31a800f03060c8c1da87c7120e03940b380e1028a1074310859681c3032c34a85cf01c2053c0b2911106e605b20d2c00f003e060c02f860d03432cbc080c5c90201060e983946f06e60dc41b7817b8b12233c76e94e70d56173ca6c40c985c20bac163872e803f017c007832326b210b400f8420814b1f5446d401f8c72218409a80a50ec6203c06482c90596007c888895122ba03dc0bd88d7292e0bec3b3886d0fba0e1481a91090702169c2d585cf00ee04fc5a5818282f716a476487dd0e6504d601480fd0269007e31c8861014a032400f834705961d8c34487dd02f60d1c3b182cb0d121f74164880f0d2a0dd481a809f04d6183c1f285a70b5216ac015933511ae01dc3b3813f030735c46ec401f85961d8c17d828911ae007c2d48ec90fba027c0bdc38b02ce30ac597898b192d032631c8861101e1a543b1856726860f8c1f48e1f068e18042af80c906020c0c07b80fd10da1d344da40c98c72218431a8567000a0a24a588073060e1cec420875d10da0ffc61287dd0b7e1b9c1c5947b02ce15e44ba90c10d6a265c06087011e2a43ac281877b199502963b1883b260e0d1c15f946f0ec61d9c3ae886d005225f425e87dd04ce418c060813b0266539c0b3956d099a35c204fc3752b15017e02f80390c720d0400783cd012f0cfc1d5878d26b20cfca8282c905960a0c3d5915c80fb0f3421287cd10c1017e1e6833f07561e3431c87cd10c24ab201bd11704660f4c74381b10686063c82e85d10c6a159c01f80372472017c3fa89a91b9e01f43b387dd07ca1f2c04f4093841255aa03ec6bf1015003e037807d10b6003c08580090b8200e431c8095064a06d40498e8f229608f41e881df03ae025c0bd81a0812f43047ac81151cf5024e0498095801e01f4037810b007218e442d914b03ea3a3a03ec0090b82003c306863f012a02940f9896f00de06d403e817b07ee26843e080971b3232b45a68a43242a0afc18e93071a324d0c0a5834b03620f441e74097a6b220240da8625223a20ac5068101165e1c9c38a81b107a209e435f868880fb0024007806f00fa06d404a85c10c1a18fc0528a1703422ce40d883d1190e0afc18e93072686052c1a583ce812b01f4049c00900722fac0bd80c880fb01bc0da800f021600242e080390c1a18e431f8971218e0cd403e80931a664b246e5409380121704007860d0c7e01f431c8039021601bc0da8971218e0cd400485c1001e183431f80a500de20240da810b012a0f4c0809307057e42e418e946f17ee024c0a5881d0e52012c61e80b305c20dd40c192c91b32025c63c41839a32311404bc0c5012d040664b92c919a501f603e80c9801e00241fb87c10b8201bc404803917be051c85c8c0903e2268203ec039183600e4004800f00de05cc58883d300fa059c60480c517be4c1c15f831d17ee51bc0a5871117ae207416f9263012f0c4c725407d80de01f4049c1470e5a0c743c9406f801200e4037835102f6024c08092bf012e05ec1a883f70b4a4bdc77b835d1251025e04b83d11aba00242e0806f02f6003c01c83510126032408081f313421f8c1fb90c11e7e03046688d9701861d4204bc039001201bc1a8817b012e040697083f681930024487806e81270024037817b06a2003c2e0860d0c7e243c1fb89750f82265c668809303e643044d080c1063a131c04b82bf05ce1c046168f3f1b2e14ac06192f7259206a42d2926b29de21ea061c27903620f4435f8718812f00242e0800f0c1a18fc052806f121e2d82049c00900de05ec1fb8039259501be06192bf001217040378093012e1f8c0d0800f00121704306863f03e625bc4a190f900720f440d88d5d04f2321c35f82bf07c60d24192810b142e28143a882e3009a03243ac935312ba040406e40c9821633c428a94f128a61cec6759353038602fa061c06f012e030c40780090c1a003c0f980c903061d9c46b87ef0b32321a0c1c5c10c7e0324407896f21f2060c15f87b10fde29020c1cc7b116e3202064c80f14a5030e00485c100de025c049863910c206841e882b4812f11a4037c183257e07240c1806f012600242e08097035247cc07282c519a1025e0078009039207cc2e0860d0c7e25c415d80c312f622844b7809303064314407882f00de39341e9810b001628946998a23144e2adc0d28d250ece235c2dd80c91a2a53b468d89a102ce4334853809702c903260648c46839301bc25141838126069c03780090b82373401c860d183a4b2469a40c9862614ac30681f70236334439d80e527d101be0c192bf0306024c1e980090b8218348a59359064a069c0e4806f2592) (q (ReplayFast.packedGroup 6 0x2c6c40893e504024bec18e93591bfe0f640a7836f068a00241708a5118de2d745738b5902e601fc00891af1ce6107473d42ab80362efa0f0c1a30fda0cda00dc0150036078401c8bc3057e080497d831d007237fc1da82ab079a053c0048b03173e2df48da8a788557182c01c83d9272643a439d8b030b9251ec4b786ef24522e645be8a79176a167c28a8ab883c300e45e24145973e2f04a938a78802b0afc18e8015177e0f8c1da81450512053c1b7800905c203040f0414580360afc00a8bbf07c60ccc1da83d307a2371c6e283f517d20c0c66d4015803605140378015029e0afc1f1831d076a0f6487483a10e760c0407282ab183a1f1c5b042ab85560d745f58b110f3a13642cf8b5512dd0d763e3834d87ea2ce2155c2ab0f8e2d8a00ac14f057e0f8c9a1831d07a2005407382e303ae4f94213867710c21e1c41d4145857e0f8c199801b076a05145c08b6516fe0c0c5b983cd07a209e21a1cbc716de2c141c48ba0866f0e6c2da8834828b2f0c00d82bf07c60ccc1da8145079a0cd65e2832386462db20a2c335057e0f8c1da83d906962db430582bf26862c0c0a2890702ce05dc7b287f0866b0afc1f1833300360ed41e8833517422f1c4948b6e866b2f145b682bf07c60ccc191cb9f060706a42038cc7184d0aee1fa87af17d10ad65c08af316ca0e245b9428798e62f546218b79184631c200dc80f1636006c24787ef0fe61fa42db85a9101e211c8b1801326b20ed415f831d0ece1d7443687b1084e00a425e826707a6053c4be80c103ea539c004813b0e0250dc0f08b6d097e2ec20f0c06f183222a45ae401b901e2c6c00d41c398de00e45be401b90aa106c20e880f00264d6431a83b503c20f341e887f528c609e40bb856703860afc85c876707c6080c01483a10696523418081d30036173c0384045808a10fa0bbc0092aee003c5e18b9902ee2c0a13ccc6f17ae30ec5be9319163d078642a841b083a4d64407827903c20afc0a78763217220ec0bd813501e60f641018767031a03e414341f79782147c5d841e184f2106c20e9359101e002415f8763217220ec0bd813507c6080c42081e107b21d1c5dd837106de12f4a6982e327da0554706937303ee0a8e637800f16f907863b1841b10761d9c39d880f2172080c15f83e326b204d442a841d00260f4c07c90d7050e3d840f04287913a1e0ca9e41e190aa106c20e81e129a603941439576851355d46e242878012003c95b8bb509aa2eaa13cc855083609e40a780e107b109e642a841b083a203c3b1883b02f61cec3b3811718de37146e18c1915ce369c189834d0a2e3eac4c98b92822f003c012ca7916da13d45da4013804a004a00ac5d10029006e0508805126a3a2c14b8e7e802b005408b40138036004c010816c84174dcc0fbc88d05460a8474541f580224ffca2241e18a06521c0ee41d381ee4cd40e4ce5304d23b720e1c80f01923e2c3538e0d1e1e10fa0a7c31d029d060ea9b8b6082f70afc85c83e30406098200ad14d11b24e342c1801526ce444208bc5d1229a222c2c39111031a43b483e40e18ba2314c15f934307c6030c33d87b926ce4494492858304060b8426b848681874d0c2e8888b119e4534029924505c2074c171408da6b2314c15f934307c60d2c2d982bf0cba174444588cf0862453402982e105c6030c0598486807700ec1958037001e00e431c9359084208f404688a5057e47ec1f1802901c224943dc928f1409038615f83e326864d6407992451fbe057c070408d8c7200e401d832b084208f401b808d022e505c94788d902f5045e7ec863900720cac210823d001e045c45282bf23f63b74a7383e30052034c389871f050d045e8a68051032610fc1a485f10c5d023631c803900760cac210823d006e003c0468117282e4a3c0bdd359057e539c1f1834b1409045e31c8039047a03ce15f934301e5023601d8037011a0afc777408d8c7200e41958421047a125c007946f29b900ee01c8639011a045c01b803b001d040661d8d030dae339a01dd359101e0afc85c813526860f8c101803b26ce03cc7ef843f00a21a02079c589229a05ea01dc2bf07c64d6409a876306520d2c405803b101e42e410182bf07c64d0c9ac8135268e16acabf828101c3220c729805fa6c63b7201bc0f3006e017c00792bf16ce0382079c03700be003c04fc32b07a6063c82e85d122960afc983946f09260d1c8b0858312d21e4c17283070e4a4da4170403780be003c06f80f307a6063c82e85d1006e027c3ea87dd0e7e21b4723841f216100de3b1803707a6063c82e85d10192027c3ea87dd0e7e16ec0f588d527da3b7a079c639117e037c070cc971846334a04fc38b013e0e1a06fc05f001e18e402d40c98dce3e2c33580e080b70f4c0c7905d0ba2159c9838bf728de124c18e834722c2375480888610f260b9402d87631c3e1c6498780c880bf017c00f80f30202037c00f800f0656053e15f930728de0dcc1b8836f119e162417182e10b9e1a1a06fc0f3003e017c06f8101a57e070a079c0f30202007c00780390c721f1c072935906560afc9838183060e0d1c11e896923c1040606f80f3803e017c95f860d0201037e00f8639007202f6195935922964e8445282bf260e08f48fd8347005225a4067401f8c7200e400f823d001e18340e483b503c2053c31c800f003e) (ReplayFast.packedGroup 6 0x540b0802500da02ae00a80aa804b056c114831d0ec620ec39d8767004a2efa0bdc3c71731058642b8bf6803f0f043a58b611622007c5ae406d80da2efa08dc5290235056e00a93a0829f2f145cf8bc30e062efa0a2c80f002504ae42f8a6881e308b419480f1125904a64018ea2823306dc9fc40238046005c1278253098e037439282e281ab29741898b0081a72c1c2e4923128b901b65e1860b028a2c0a00dc6010be6137416f84da802b005400d8329076a034c06a8a37079a046403682788233217411c842680db03541e6806d002a006c1aa83292176314c15f93070a1a17f449290e902c20e8440e8301084e04ac098825f01fa453424e81dd0002407414e907281ab034c03680d507b1034e00a83d100da20240bd406d802a202400d8329102a0ed49ac8ea721760afc98385f3040624bc4b5841d10ba01b41e683d1074243a41808e0d01fa03dc0148e5302ca3b749b18051008e09e4004840d12ae034c0078b5d02e63cb43878e7281a70fec485912704963e04740829d1f2d01b600a90bb12d6080c98382bf1012004c9ac801b065201b41ec834706de3b7406980f90602041607e8029177503e6142939680db005485d896b0e2e24bc42e841d04060afc404801326b2447400d8355065206d41e980f90f62008422d86770d0620ec3b490d728364ddc16f82a300121b9c105405381a6064c532402190124474311888b0b0a42b434380530759006e00a880900420f34036841b06561a54abe801b04c21f641f182d1170501b6010801500da187c42e80d511e501b600a806d00420f340da83b51d4e4c1c0a7833316fa003c5ea8c43125231ca036c02100da03561b9930680db00547538021029e00841e9823d084e00544048013223a002485d82bf260e25ac451836f05c20554987820b280238349424021863a0054404802100260f441da8ea721760afc98390e9074a0e84180806d04f2217419b892f170a1ca406a406d80420afc00a930707420c041d290e921763a9c404801307a2041442e833700da24ba082c2bf0602202485d85f32612080c9838ea7047a109c08281190247207449241198be625ac9a285cf29ee4d8c9ef41098e5a07fa082cea7047a202498482bf0012112c0cb814b262638340d28a3b020a05cc7968f2b052e3cda082c1f7177d03563e08009032e1f941a583e305aa1f8458a8b7122422f22036c7b915be1f940ad87291222048c1754021802a20240da8ea721760afc18e930702f60f6400985f304061ec429e911d125e382433b867d0d0626fc20e883b0e761da4010830109ee04140b2812900da0b848a681b312ae12740d2893502321cdc5418ae9156220f453b406d809a4c3c4884021a7fe3d84008953c803723cc3c48660802b00549ac88a5057e0c749a183e300420afc1f1831d26b200540fa80d5079a0d1c1b782e105c609cc084831d057e0f8c06a836f05c200549ac81f5079a0d1c171827301620d1403686f5003617bc083818127b21da200dc31d01aa0f3415f83e3068a0dbc170801526b207d41a382e304e602c4036873b003603541e681f5025331e45be8bd7107a311206ac01b18ee2df4035c3f51875006e15f83e326860c744529359002a006c010c2392216081c6f38021068a0dbc5dd80cf05c20b8ca698e530dea1b3c99287688043005418e8239057e4d0c8858de707c64d6401090e906920e8418080bb01ee074c99a8e532a763b7491581b301a9008600a82bf2686442c11c812f07c60c7431883d90ad617549da806b0ca604a4a9d953d276e4c8a00dc2bf07c60c749ac801503ea006c01083cd068a0d1c1b782e105c609cc058812304be01b4084c85f0bce042212fc2ff226101b615f883b250a4f640c082848043006c01082bf07c60c7400a83b507b2564487483a507420c0407280bb066e00245b085c515da2f0c60e807f0bc5006e6ff801a804307d418e82bf26b2005401095910bce37fc10082310ab60f6442f847d26364b942f789e703024f643b4883a80430afc1f1831d002a0ed400d8021079a43a41d283a10602039405d833700120d742e2837d07ea05cc5f5917d214647da010c25f083a006c0fa82bf07c60ccc18e9359002a0ed41ec814f06e20d1c1b9836f00120b8417180c102aa09cc091806d05561d84010832305423d22084c0b10e4a1c7c008829302124fe496b4273860e09cc38f839284bf006c15f83e3063a00541da842710be097c1e690e9074a0e8418080bb066e00240cb835d06fa0fd40b98d0315560c4c796437d96da0e445cc435d869a2c0a19bc6310ace173481e84f700e1097e00a831d084e217c00d81f5057e0f8c19983b507b2053c1b7800905c20b8c060825f04e6048c155832311522a14a048c1a8557307c4548bc484e70c1c18086cf0dea00149ff876921ba004212fc2bf07c60ccc1da806d96222d8c1818b3a80370afc1f19343063a005431883d3046e0f442ea8315003615ac32980e100d601b488684f710764a1433593d91ec209ca036c10900da4ef489781e680d70f441e9830706021b3c03593ff07fe44bc94041f5857e4d0c18e9359002a237440788570ec6443c89a89eb091e211c00983d900521fbc3ae886d12fa07d425e40219d9e3b042b88e7a80370814010825e802b005400d82ab066e0e3c1444337802a0aac00d82bf07c6))))) (q (q (q (ReplayFast.packedGroup 6 0x314c4048bf701fe174408180b7262e0f3c40e84311115040e00282bf234a0c7408440ff800a42ec2f98015004206c45c49307057e469418e844b02960f3c00c80b32a7903869af933705d5035653c803915cd0086010815b0177001485d802510ba4d2a010c15b000a38241148021183200840028e091a6206a418e8005036a02ec0108e091b8e0b3c203883d0fda1cec983839f250902ee01080051c122efa010c02502b6001420f80210176056c1148b6c8177056c20f800510b602ec0108bc08177056c20f8005017600860078a5f10124d6415f866914be188c01040bb8176001442890bb173e07c42958bc52a82031e2ed86428177001442d8ab501762baa010c80921760afc9838c530f624f6c3dd802108de533c44140bb800a214453c860d15de4b2441e95410b8e1cec3a18503114a2b549438ae0813f1ce404f40a7a9ba0db203fc1bf00fe552a04fc0c71afa14746c8408fa8ce023c08881151dad01ae0c18c1c80b71b6426d82df24e900160028c77000a029c02d91a500d5016e04f80c3000a070c0ad8005013e029c055805a813f001463b8005188a056c002809f04622f5c00280bb01aa308c63c40d580ea027a05dc15b013e08c40028a6f16e62dec5b2807517021ff42038e17042a03945bb8025114a0afc18e864f27ea0c0204fc09f0176034e4308024817706fc0ad93950479029e0028b7c813f00140ad809f046e08c458b8af3161201d46118b20813f00140ad809f0176001405340bb845202bc58e405b850e016c11e40a782b608f402d8c6e813f00140ad8af314de2dcc5bd8b79045214ac3058b652aa255040d4896f170243e418e82bf0ec6203c1f4883b03e21d9c9518b76811b00542114025802a2fda002c0bb011a0014061809f02b608c411b8025002a029c18e8bf7057e4c1c8d2864d0c920d2c2d993470012065c60e81730d6e210c1898f55078e341a053c08d000a056c1188025234a0fd45f5815b011a08dc00291a5002a2fdc32493070c9a0c7415f834b0b664d1c0cb8009004a0fd432788a501a6027c05d807f018607cc35b8843062618f4678819f03e600240cb85c502e63d5c73b80a7014250c410740d3811a001489a8025234a0fd468440bb811a056c11b80bb16c1030e00a80d2817702340ad8237000a00948d2834c813f2bb40128005234a0fd45554075802a0582002c31d02b602341188237004a00549ac88a517ee030c327885f00ea027c6998ab501760f1c66e8d3717f2288469a81f30c7a001469140bb811a00545fb885f013e34cc0ad8025063a01d455a831300fe4c1c9ac82371d563aa428b852301420afc8f58a211a46035468c409f80ea023400a8bf710be4c1c199831d0186056c11883c10176027c1898dcb18360c0c6e4409f80ea02ec03f83c1011a00545fb885f02b6193c18e80c3260e22949ac8231046e0094755902b1d5202840708c1b0a2e48ec4f98c0d07ea42cc9438beb05fe027a070c3c1066624a46e683f51b960afc28b85231a12296c6d68d9901ab0d1c14540bb80ea023400a930706660c74061815b04622a141e0892915dd01d6046815b046e035459d4005813e001403a93ff09f1027e9838345068e4a143af87650d1202ec04f40d5811a00540ad8231004a08dc18e80c316c22c446118b628187215c211408d804a056c00a808d045202bc5ae8ae7063a108c6e28a4f0c6e2c6c15f93070bf6203c40883331b8e55d443091a512d234c43da883b250a068c1e087ed043600fc13b839b0b7e096448240bb84ce1f743a694f7148e22ec3508224813f099c52390e70d4252b4175408d804a027c0468dc5234a55d2046c15b047a027c0d88025002a003c2e881271aba0c7435f91a5057e4c1c0469343069637540738a0502de0b8a04fc15b047a009405d833100b70c7400782bf260e016c9a1809f018619ec07340bb802a2fdc42a831d02b608f40128763107621043b3805b00de0a2440790b90bfa051431a80150175016e18e805a817704b416281d900e1009600a80bb004a034e42f8bf6804b00948d28bc30176056c11b8b0302f600949838349069600540ad80bb046e2c0c1188a7900fe2f041be83130012034c7da895481a73aa420f8eb6817700940ad80bb047a03848ac810301fe0c6c00a81b90d7e357430193070692035205dcbbf004a005418e8bf702b608a407091a501a60a0415f9343260e0d241a581b10d7e35744f28a0501aa249417180bb229a4d4c445873b0eb2045a06ac2bf063a28140158751009a0b8a069c2bf017e0c043c5875901764ef414c4025973e034c18e8015004a217c211402582b600940698231178a03545e1811306664c1a089c3c10645035600a815b004a034c11b8231063a2f143188b0515e203543fe840711f2385c0f880e5057e42e42118e3b060e0c04408864d0d9e54641ff40d3977e044c0128b9f17860c7458180d30ffa17241e0947b12de0afc86786ef07c60ccc0f040d394fa2f1c30580d28227056c1148b6d057e0f8c19980e1004a2f145cf8929029e0ee4004809f1731038618e8025002a275a02dc05b01c1009600a8161004a056c00a8113047a1e847289462822700947438281063a044c00a8d5d0fea43140a2880f28c60d2c1a482bf0ece1cfc014816d04d20b841718acf20f23c5c5cc406da01241841528ecc804b) (q (ReplayFast.packedGroup 6 0x17440d880170032089c311933726be063422c85850fa2014ca67809f159a269c76d881d0bca1a2200ac5d10362005c00c82270c464cdc9af818d08b216143e88053002a0f4481f94cf046a01b4a6a86230ace0774434803101fd01b605a81dd0eb6518a035c32125bd014e31181b1002a0f443cb40298c4606c400a83d1207e18c431b818d0b0a188c2e894cf044e09043cb86330c62014c391881d0051014e2fb86350c62188c41493d501c100a62aa81dd1cb1009e1e18b7c803f00a49ac801f000a01ac01383cd07961b4c3c69103233a32a402982fb05f23e6c126865a80d700a401383cd067e0e0c1c281670f821f6c1fb8008804f00146438005004e0f445c8806b1855009e0028b9100da4e2c00fc639003e0f341c7878d22060be417d824d004e0d04404869519520f3419f85af26b21d3c881878d0da6297c0d88009007e1704303908b12e2431c0f795050596421c1358688804f007c1c786390682001400f8b67034d007e0028b91004e001431c8039003e01bc11e8e8f19a101be00f8027000a0f448a88cd0803f007c036c0051856321c035c039165e3ee45ef401f801e18e4014806b07a206c43118015000a09d44048b891aba049c2e88c2b0d7e127c036841f147e209c00f806f03d637442bf909b238901be2e881d50122160c218816480db4a247c2806905e60bd4126816480d70f4400281b10c46005413a8809024e174435f849f1dbe28341408164802b174400a4029804e00146684027804e2054037806a804f009c03683cd012e00a2036c00500da00a419280270c720f340028b6706c901b60578b90805300a4057806b800a2e42014c639004e00a440a83cd0f9a1172029d1090701012e3738101027241ca014c029102a18e411e807d004d00a60028b67004f00145c88005004b0fd464340038d26000a00fc5d107a20014373826f185643ac804906100da0a3414f901f208e46644d782ed268500560c69464800b00940138005003e0d5400a8029075203c2014c025002a007c0138103017900960138005003e0d5401280531b8a024c014804b004e0aea029c0250096001400f8355002a00e49c5802900d60054002802500524e2c01c804b07ea0262012c025004e2efa012c025005300546ae801f000a0ca40468421114a4c1c8fd8349069600a402983930f0e074ca9d8c5929a5014e983834b017e20c40b440258126001400f8355009600549c5930706860ad419980250669012e055801e804f030c00f4025973e0ee45cc401f80a646940298025003e188c3ed8147002a418c0c48191048a20248aa800500264c1c01d834700e900960818053002a009c00f8005065242ec01282bf260e51bc1028203068e052c40e804b007601d607c94d280a7029400f807500a600141948015014e446caa681031b862d746e38c19149e294428685431b26039407e91f70d16369a053c103014a007c03a8053000a0ca40da809319fe34c46e38b5d18320b3c41e86c7080e0eec2da839c814b007c03a8053177d01d60028015047221745f8405f90a204a2029c05f003e0014081809300ea014c9ac91a517d6285c59c87c701ca150a04ccd0917d633741c48b3880a7007c03a800f0c4620240da80050652005402987db22aa09140a390630e521c5c0c8818921764e8415f88a5260e00ec1028301068e0dd418382851dba1da41f9813b09f5014e00f8075001e188c0818809000a0ca485d82bf04064f6c85680531dba4d8c05c407580be01d48d28b988127024c002405f800a00542168099001e007c0818351000a0ca400a850d21760afc10181231012188c1a890ad014e014c02f843e8133040c1a8801f00ea2c0c0028329002a55345b6819f13c2279428690bb0a862ec40f880e523e2410a03ac0750206007c5cf8b0307123a9c5b64093845a056a03ac821003f001400a9569003d00ee07e8664803f007c0028329002a0424069401f81e61f340798075022600141948015084208cc01d809300ea34c46e18005002a0ca42108233022e46dc407869526b231bc00f82bf260e1d8c0678bbb06020d1c07687670eba21b49f68d931b4e099c25e85090132539c09d84cd1afd024e03a8005002a0ca42108233022e46dc9ac806f09b202944b790cf0126307469a87c701ca4c1c3b180cf29a60ccc076873b0ece09dc63b801f1b2e36ac2cd839a812701d40028015065210841198117236e037c5fc8c1b09b225cc47e85c90c1a01bc0028015065210841198bd7003e262c4d981c702ce301c03c80c90b9e032c8dd8c090126303208bcb5d16c2037c5884113820600ec5df8b0317861724a3d8971127a182c4f080f3000a0ca415f93070ec6033c1a380ed0ece21b40fb8bb1176a099c45e40f3800a0ca400a8423000a0ca400a80f3021308e421040f3800a005443080f31aba04d4084403b802a296452889f300762792084c86101e6203c00980151aba001485c930704060d2c3d381d329a60a040e4802a82070014119815a81e7218440780f3057e4f6a079c861000a005419484210466203c0bb80f3096a10fa04fc09f0e6e2b443798ae481773d6c1b0836306a63cf203dc07b0b9a32e2010c623124d0016002801513b2056c0108229017503fe8c5934c816f17448a6935f271a222a010c015000a056c010823d03620c7485d85f31712) (ReplayFast.packedGroup 6 0x5260058baa828b0ff400583f881f708041f44047aae6011c431862501f6559c43440fb81f6011c434816b04a503ee02386d9198621a206fc675095a037a023c18301ae063401b819101f6152c0c68047048a093c0a24047809a011c0a44193936e240c0ad406b92aa0d249a38193269e0b9499b8024801301ac004402180420022129c8eb0011006e00d800880b7016c0044023804600220c2c1850011053e0a78008849b2cac004414d829a0022009c0130011051e0a38008849725a400442458f6e002211ec87b001108e62578008827304e4004412d825a0022095c12b001108de1f6800882f305e400442338ac60022094c129001108b641d80088453534c0044227ab1e0022093c1270011033e067800881df03bc004422596ae002210dc9e70011047e08f8008841f2c6c00441f983f20022082c1050011082e20780088297052c004420788760022076c0ed001107fe390800883fb143400441fb85b200220c3c187001107de98b80088227044c00441f58cc600220f7c8c100110786abe80088203040400441d9a50a00220e9cdfd00110726a9d8008838b539c00441c39dba00220dcd353001106dea37800881c3038400441b5a176002205ac0b5001106ae16d8008834f099400441a585a600220d0c2dd0011036606c8008833b0b1c004419185820022068c0d100110636196800883130c8400441838e4a00220c0c2eb001105ee395800882ef1ca400441758e3e00220b9c269001105c6133800882df0b84004416da23a00220b5c72d0011003e0cf87fd0b8a0efc90a83d704fe003c457816a81af035c004416b852a071a0b4cea7001105968d2800882c324040adc403263d001621a8009000a3582031c61f10550086031802082af018c93e414f80c62b3a0a6c06312f9051e031816c828b018c3aa413980c6150a09ac06309e104be03181fc825b018c2a7412b80c61132094c0630299049e03183f2819f018c067412380c6189a08fc0630e3103b603180ec822f018c939411380c62812084c06328bd040e03191e68203018c0d540ff80c6047a07cc0630b2d03ce031951481e3018c64e40e180c6394a06fc0630929034e03188828193018c8c540c380c615f205fc0631d9102f603190d28173018c86a40b580c64252057c0630d1100ae031802a81573afc7be867b1e5102a65e086d71755029e1dc8d0c814b0afc004409f87860edc5b94099aa1634f4560409790d642c204ad3070011024e519800b13c102461718008811f051c004408d8be24caa03ecce300df002c5cc406380c6017c51a40638016279202fc0050011011618f8008806f0b9c004402585d2002200fc7650675003e3fe85c50ac20efc1eb881f038a23e470b80630d8205ac0ba81fb10f209f2004c00f172200240128cd0801f003c40a845f1989003e5c88009190e28bc5c8800b193e007c64b8009190e00e45ef8037165e003c13a804517be325c0058c9f036a334c203892906b23fd47b9841d200101165c8800b193e007c64b8009190e0ee4615403787764c62004cb910016327c03e8009198a00e404a860d17be00dc52f805f034100de0058c9f006e3342004c07d1722325c022800b00de17d4004845f193e02345ef8091153a023c5978c2319a6215c0ab4091811a2f7c2fa847908be002c64f8c2319a6215c103832f1c7902362fa800b193e37fc46e88e3165e15cc2d5819d02e602344d68938811b17d42e18561115e22c47d990c7196e38748868cac808b01f464b845f1722002c64f861b011e2cbc022808d17be19542fa812b0ab6334c66587fd0bbe041c65b40459722002c64f812f153a325c22f8c23008a334a047c45f0016327c8ec8dff19a6308c5ef408d8832327a03ecb910016327c3c683cd22060cfc17d9359003e201ca8282cb05920a0c17c824d22ba3314037d563193d011630d8c9f10ae27ac24790b1257e18c42e6810b101e12cc30d865108be20543f79359101e042c9aa886d129e1f749ed817105e20bf4022808e8013002464f800b1719014e6e781b11006014c037407580162eb2037c5d10362373c40181fd1006188c6f1951b295e20aa036c6230fae1a9422986b480d7188ca1240538d0a19cca8d404b96fa002c6278bcb0b262a2201fcc5500162df2014c3a507c5006628b85111a7d005e4fb800b139d005600b8015036217442b3812710121fdc33c816d08ea314c2de40178f2e0f4414187f7281900560d885d114be188c2b3818d044e533c99b935f0b0a014c00a806d00d600c400b92df01c2207450181dd0095005e03581b10ace174401487f70b7a1b34018806d002e0064311933726be063422c85850fa2014c01f8227299e26bc0378321159a000415f82e9103a409c803901d20ea02a4784406f863e014a025d00700960da47b3406b8ba2005c00c8623266e4d7c0c684590b0a1f44035805280db014c0c685850fa2116431181b1207e533c1138019002e174403780ff212a01b4070406f8ace17440d88623266e4d7c029903f299e089c018806f0e464b7c3d18a3e80df155411a8558802b159c2e881b1002e0064311933726be063422c85850fa200a4029803f299e420c4d7903f044e0054488813d028601b407f80312b1e1562036c1430c9e3b5201fc03f00d71a2484a85e4802b014c31185d126be4cdc03580150a06))) (q (ReplayFast.packedGroup 6 0x31546a081a90431094e62a80831a81006600c8d4f0a5234e20a4c5b70b521a540a4424d821a017c125c1651a19052608088ff0dc21282086c80f11ae1fa40b2800b173e002c05283e9041e07c404a833302ca2db40d48401211e231448183bd073102160a4826714d6224c0058085021908e60ab83c4846f0e841854235802a1f92118cd4301d22fea115c01b0a1614446cc8d49004635b2110c1df2771029e09e8c54813f027c0538c548003099c000421d85360ac4749421981060912105c185033a01bc670827119ad02b60568ac483a744b40a241c78ace541a0cec06f1669022e2408691006a022a054c0a916f906160378b9682e7100c20b891912421bbc45592b30ccd050602281b88273111c45d8df30b021f4425680ae825f182486540df8cda037a094c80907d101b6393806c822f05cc0c240418082524a08ac2550f7202ba088c05f046d043e0b281388187200c097409d8a1610e408781150222212485f405b8046003c03d800b0036027429d80a500b62bfc57d8af908721474111906f0182116c061405b813a14ec011800f00f6103400d805b0442097c07740478a76041c023409d8046003c005801b022e04a43088b031762002c5d584a70a161ff4316800b08ce172c0408f2104c208842b08825013a207c49980e5173e24c40f891be8253103416b88cc822f002c5da40238046002c08b8bb48187498c0124023825201ec9738ec50be61534007801b028208ac3fe810b0312008c273800b03121c6c10380c3033a142c5cd951f16d106760859045082a417c0ef8ecb265a044400893c71e49050603d8ec50be24b9c007810b081a083c11d412980f63b142a69177001e002c00d8bb3022e2edc285812920d6100c208904517424d0c177915882531034463840520d5045e03d837a801f01ec00780ad043a0982056c00b14f1003e03d800b081a277c4f18a790aa602b44d38b030442045c5d59177119a0fc400782691731045e005801b00f602b42a989a70442083420681170de22ed208bc00b176210e423c8505064e045a087c09d021e20b208bc7ad20dd03c6801849d0dba03c203fc07f02dd023636290d880f7216420688cd011a059403d808d1c9a002c5be811713c22e7c93289bd124606240a08553046a04140944141801654bc53c408d81e6023208bc00b080a054c5b6407b90b21034466807b01e7002c1f88b9880f7002c5818165011a1ff4005807b04c227845cf83bf04fe24a447c83d71c2e0c3419981f104ee039405283eb060a028e408824a80f701ec65f808d001609ac5be408d881a2164466407b82ca002c5dc8859081a233403d800b173e2c0c1df81a324ca26f4385839d136e23f42e287fd04fe071c14a8b7c80f7002c201826880b7002c00d8bb0808f1d64129401b808e006c0fc805f1589011e051801b00f607e40058047037e29ec08b8a7c808f07e402d805f008e002c00d93b514f1016e02f80470016006c52e40478036028c03d804716824ed444a8a73159209945638c2302ca2aba023c01b0146187403d844314c2011c6ed401b8036016c4598c9480bb34e40058ba88037016c00d81830312093411c810b0046040c908818900b6151c03d80a300ba110c0c18141011a0524700800100b601ec051805d088603cc28888c91aa2028c00581a5022e2bf2079c05b00ba03ba046c1830a8e01ec085805b0432028c02e84430036050401181830a8e0674408808d102603cc22483930c89067611c83e907ce1a540ce81d28283489c0a041d3868e151c2e980f30851052608582670016237a03fc79b004901761188eb280b701fc08580a529f6017c0c1805d04b2024402d81d281df05246a0405b8c3a12ac10580d90a8e016c2b3818321561acc2ea86310bd21d642dc908301dd09662a3810b0c3a098a02ec4ab0c3a151c937875909c61e6c85584e1009e01720e9c85f0eb208ec712407f80fe028c03d81d30016017c12c83f50016059467141d380be2db40e980e900fe028c5d3826f04e61c14a6890f9119624644de952f1c1e2e02139cb9f04df05945cc83f100fd074e5da800b00be354203fc07b1b5601fc0e9807b1199074e30e807b0c0a360a03fc61d00f601fc18a88cc80ff01ec2a38b610a2211e4085807f18ed028e0518482834b002c5e24117803606940e9811704d71ff40058a79061e09fc134c165173d074e0e98de0822f103400b8201030608e40c480950436040c1a2811683a7214c02341a584c210140fc8261033e002c206823b16fa29e48cf83c9061e3bac0a44047808e074a00dc1890306006c05280908037151c8a681830036137c04681a507d1099e30986e482a30af41af815084cb0acc53942638ca2254c32b426180162db212fc081195d096660088b9119905462198b4081cf075c0a8837301cd094e27f84fd0b4e4b4204fc00b013d00e65d380391abd093e3519082848b0c6444b90f912862602121c51f088108f60ef813f048505d63fa83b281130abc04440cd82ea03340894099848a08f404c4245848a2b042918dc2848b148428f8ac2847b08f4122852d055a351a122c24504c62b0a11ecdc31a8a14b412241dda8c608f203ac76b0a3e144c03a81dc848b09146a68517158109162958513157d07768ea85131a8506460bd8177099a07720c6c75703120c1a013c00b004d) (q (ReplayFast.packedGroup 6 0x3ca201ac80901f5005e0b5802501b2053400b8637006a4d640cc914f280a023c10080df07be005433d4035802e05340b5802501b2034402f803526b2040c0a7804306fe25ac064821f032a03ac093847521c21fdc1ed404381b201940a4808e806b05ac021801702ce017c04687c10fb600e40f183f70111005e0b5805f002e012c045816b004a05349ac814f00be035c00b824101b205240d780c7033250142e8806d0fa2034c31a880310da00d4a9280bf03d9034e02f804b002e21a40f040c786f20252055c8d305720512046c16b00be022e330920702d9012e0b580438312024200bc14d02d6009406c809100be1894318808f0292175402184d121ee17b4a40837f06f2072c0ea83df0bfa02340258251000e005a025c0d1000e10a2021c16b004a03640a6808f029220240f086250086193c26d87bf095a0f7c166867b06f200540cc404382d600940a6808f00864ddc1bc83e2802f031c00b404382d60094312814d01c6140c8cf919b01b2023c0a485d51012017c00d863101220c3406b80c10ace297c03e806d26b203fca08808b0086076c05580152a4a1cec7c2804a811705ac01280d9029a023c0a485d5003618c48cf806d0ace2024312935901fe504407184c922d2034c080805914be4d6402f856f02d606fc25b881507aa005414086eb01ce05547ba8f791ed239f414e808a82ab1a6438689871312449c88c8961088a3e4a071c0e3290252b20a6c15d02be0f7a0a4cdef032904e62eb855681bb187c74440b18162037402682fd012100be442888910de23d418b802e826f1a8c08a40f9901e187c42788771d121aa407c4133a6b203e2096c00b04ae23347fe90890c320f64105819712b504861158d50819f02dc0c486e7034a062400286d70016017c0228b6d019e1b5c005840514f214a421540cf90d209047eb40b78312017c3738c5503120014022805f158a14a436b8083016e21a48398ecd047a3f5a05bc08306a2017c1ea81b1061a18c430f85d5014a00a41f18129074217f42de8465016e033c1108ecc816f06ac05b8adf2159033e04184f321de396c06780250182048444d89370912122c21b85c30dda022208dc1af00ce07aa08bc217180102667118098817f02fc03340c7818e3a7c08b81371d2d045e1548b48821b1b2c9f9409f813e338a064c6770cde03240b641059bf608ea080c5d503d901ae2e6861b014a02549a4834b00d503b63e887d7015d039e7e88fc51d1a09247c640cf903a0dcc9a840c79d3e0a9c10e40c38eda414a059c5c9160502b6aa085dd018d029e2e78139088e1b6c24c40078312001a044cbb90016355a03bc44101de1b5c01f405798ae2a2c28b8c5a806b0dfc01a8057001601bc038c3f11785015e67188cd07ea2e9a01ac05706fe4d6440188d9006a0f741ea881d039a1fd406192391c9e0bc40ba86970049015e1bf9359100623641ee83d5039a473c0619239103a02440c082fb0d2e05d201ad1cf07a900563eb87d1002a02ba019c19f056d006618883131589004e9ac880f0d2a1d8c0b281b7014a02541f48333068e17f4300812d015a21b40b88013008a03b408281c3038a0304099813b0eba1d5c26693c5014a0c043b3805f003216a442094af0ca20644822822320e63c947589027090200d404440198ec618d44ee848f0c9a0ffa009c095068e4d64056886d0ece1d5c0db880f014a0fa4300812d0ec618d402b848f00be083c120823b0baa004c05283e90bfa01c40f8809502ca0ffc180830d00320ef4086401987d217f402f8241047617541ff864f068e004c9ac8695003202a41da81710026017c9ac8695006616f403b8101216a21d203bc6e71e6a019c05340338b72073c24d80a6803317f402f8241047617541ff864f00e205c43008333003216e40e781d10396126c808838b1dc6128435784db159a3ac48098ff71e3640940198e948033017c120823b0baa18042fe85bd00ee033c5618d4f0032142c43a80b31a8d033e02f80cf157e143c2848abb157a21d408f88b501b20892067c05f0032145c29188751a8602ce0c5811681532b146a88517088101de02f8241047617542fe85bd07fe01c40b8833306a201dc8098ff71e3640941f08291051e416c75884910dcd01de02f823b048205c439d86010666039c0eb81df00ee02a40128e0d014d02a623280c1002202cc027814908ee127436a87811326266c4a1889f158a0474118913b1aa101de758805f023e045c26d887508c2094c09e8a8880af017c407820f048208ec2ea8095068e4d64056886d02e21d743b387570e7606dc05283e90c0204b40f881650d2a1d8c2dd85b71082098c05483b501ce075c0ef810d02360c3417b82f500ee034c02b8559023e053c112405780be0904131850302e2114402b80c1019e05265618d4f0b262ffa08dc16f012205347068155222904360058b6d173e29e41ab949e8153203c107805f036e210413185b70b7602541a3935910da05c43b387570e7602940b2810d0dce046c00583bd0152418208dc0cf1ac104362ea83e90d2a42bc08090cd0316063c8e380251c1a11b2067c503158a2e9c6a88c011a1a3154aaa81a901d2225c4a6811b0a8102b640780a507d21804107816500be4d643b190b111ae033c2db82410476512c32784f9015a0434126822d02920c346b08d511802) (ReplayFast.packedGroup 6 0x52a013c05f102a08bc39d8096802f017ca258441001a002c00b8d49101e083c60080a507d2180404980f9119a16840138ac504da3544284804526863e9c47783f519c6004c87280771f49009e02f81f3101e002c29180c5087a3544a3b95430ece34342db81a9286a140200bc05f28961104006800b101e083c6008093001e2b1400b801302ca467c686803d00961b9c0d4852901061b5c1228fc90a5e354200bc05f001a002c04980f90585003e07c880f014a0fa43009343012a1d8c02280d70a9207240b784dd023e0b9446d914c801b017c5d3801716da02940068b9f001e2f1440783e903e20ef4a4f400f80be2e9c00b8b6d001a2e7c2009215123200fa006c05f014a2e9c00b8b6d005e024c0b2809500de0d2c0078a79006a2f140068405088208545da8043101206d40f885fd0c0200cc2ea81b1006202d40318027080a561420b873b12321bfc87c81370426030c07282368067017c5d38b0306ce00ca021c05f00e22e9a01ac05f174e005c0b2806f16da00bc0498034801f017c5d3816500de005c5b6802f0126003c5e2803581f201c2007c05f008a042c5d3801716da00bc049882f080a003c81c844110c607f40878bb101ca03f45da86c30a1209ec75e95308047017c01180610881008e005803516da00bc186944b00360b5c5e28bb117861014007802300f6012c28e88d1176a14ec96b89a72186468c5dc4035801600d435d804314f100d60058035173e437c06a8043861e00f200bc05f040218dc00589e1002e2efc0b4820f014a2f0c2fd880f1022182c5e288650092010c06a847f11ee06b40728bb50a2a167489b86c30182062401b9045030604e4066404380be002c5df8043151a2e7a024c01700162efc54b90df00862e7a00bc15300162c0c0b4820f012a2f0c4078333178a015c00b8b9e806b002c0248bc5006a054c5818169012a2f0c1998052806b002c0248bc508061fb45df8169012a2f0c19986f71c1e163c4db8415125500be02f800b177e083401a8bc500b2458c95e90b126aa123c5cf84410e762ed420084f50a2608fc7df8a7920d606fc0a1813b026204fc81b8f011e3e3aec188802f010d016602d806f02ca017c02d806f001600d45e28763177e2e7c02c89dd10d621040c4822c80b3017c200800b13c2213409a8441176204bc4bd892300b1016e02f800b006a2f145df89e106a20fc45e18095036a21340b181f1088238b43fc95430e762ed427a8a7903fa2ec409783a712de039487c810f211e2e7a01ac05f00162efc417803510d2219402d806582f207fca0c811080b7002c1348389242a2c0c4b78a5f21162ee201ac40500b600d401e816500de0f0c82c8045012a0e8480c403580162efc5cf803507122c0a01ac05f00162efc41b840513c22e7c0d480ad242a0b3c281896f21160224032806f14be2f0c47c947b03e2171c025803d077a460401a815b08820c34199871b040e029405c406580be002c5cf921512de422c04480ad07e22f0c31181e1044e090c5d8405b80be10141069184801b002c5e28189001e006c011807b1762012c28e90450a762ed40068b0302a62db42028fad11a2191c1138bc2801b002c5e2807b001e008c025801b17621474822853b176a042c0df8f210102016c0068b6d1d5e173430d91ff22b10186188803c80bb1aec02f803880b3460401e405788060efc0d1816080a7383c1df81a30325012e02f80ee809302947614043801602cc58183bf02e500fe1de8416807b017c01f4035880a20dc20b401f88e2007a014c20f020e43fa00bc16501e500560b784d30121001633586770469000e0b58091004a000c002808f0fb620240f080d901ae05ac02f869507c6051c1f485fd0c0208040828043037a49e43df400d801629e45e28bab173e1a3458140058006023c006808f00061f6c00b816b004a036425b881526b20e0c1a2833f029e00141c18351005200547b58f7b03a6440200ac35100be02ac0208035051a05440f281bd00d249e47c3400580be05ac04881e10006005c04787db26b220241f4802507060d140a7833f0092036406b8791002a001201ac25b04ba00f479c40299e623edc7b88f910d3e091a00ac5fd02d6017c06e919f021a49e43df864b0236019c04281511d09001609a886880072024001820307d1000e04787c1002e05ac01280d700be00d40018005047600547948185033a01bc5528be50d6e338200ac05f07b90016001808f006a05ac0129359029e078400b80d901a2035c048805f000a005493c80290b52175409487bf0f461574aa18868805320241f481af0bfa17e43df804303d2079c01480668087193c4434015835e429c71a85d710ea04a401493c128250016047880927b5000e047801700be000c9b383d5017601f2001c16b004a4d640a781bb071a023c00b80cb0ace00d402c81e11012035c048805f0c4a04a42fc804318fa174400a805309a2093ca92879110d2001403e948125220a0417b804b0006077c02b8f53027a3c340308f4c800701740018f4080bb000c7a287771e85000e1b08f4b1ebe000c7a7404b800a024401280c1009601741b183691ff21ddc7fd405d86d20d8c7fb404b83be015c1b4804a80af017c0028057019e224c28b805c80af2df402b800b016d012e09e8fe71fc20ce40fa404381ae017c11d807d07ba)))) (q (q (ReplayFast.packedGroup 6 0x3002002c0070052017c006800b002e3004002801180622332002c05f001a002c0198ac5180207cc05280031a9203142208037004e001c0498809005e0014031801d004a00fc7978011129600ac01e930f20f2013ca2486ed009612346ab400580be024c006800b002e35940038027006e00cc56280031a923004017861f1012029406284410e0205dc016882727ce1f040258ab3011229a470280210476338c002835b1a1900b602f81770e0220546a48093103a010479781a1205a00b429a864f0096491c82685911f4100b6820902104723fac880802d0d3a0dac9f8404182de00f40208f0503ea3bd4783910106d630ba020c5350c9e1ba402586d71dd100be062804103561bf40178ee0808320240f980a5018a018c00e803f0c3e06d404a860104062b7c28081570b9a4d7a01fc05f001611ac238804b021203b4671929b1aad000e02f8037000e005c006800b01261874052803f1aa20cec27184ab0b5a218c001880902d60154091403f80be0294006800b00662b1400b8441000e35943a1803f180207cc315863d107a4f0c6b18d0d1682000c0b5808f012a0cfc35883b1000a045201fc05f0882003400580171aca00dc0a98169041e2d0446688630ff60fd48578ce30096059443f403380be005c2208037004e001c006800b1aca00cc6a485330a9235443a18045208100ce02f800d0016005c22080071aca00cc3a18d5101fa0502019c05f008a0034005805d002e11040038d650126412c0198862806f017c0138007002e00dc01f8869008201147d64041808a0104822403f80be00dc006800b007230040f98d5f004e001c00b8d65031200fc0fc8d490086017c820853f0aa235442b2804a8087017c0c480430c1a18b400588330c8225bc4b880491aa247ec29f84a51c7e24c2024c9430c1a13a4a3680e50281010e81980418262050201fc05f031207cc306800b1f463ea4703854b0a7e15446a48d510096171c1d1896f12fe20cc7cf403780be00340058ac5006e352401c8241180207cc6af860d000e005c6b2862d0b16133c4b780e501d235441198869219238647ed8fbf094a049201bc05f001a002c01c8241158a30040f98d5f0c1a009c00b8d65006e354410b80e90e8641dc08e8441018206240bc88651f5900de02f800d001600e41208ac51abe18340138007002e3594255852d0096171c384896f12e625ec3778937114200dc298844110d23f6c7df8833038200f201bc05f1f4606244348fce804f017c003800d0016140c0138d5f006a352401f8ac50a2a149c01b8d50807f017c013800d0016001c6af80351a9214cc6a8851303f2110201ac05f0a06141c29085190081009e02f8503000e00340058027007e352401a8043088245dc42c804b101a1414a3586f11aa1010e02f85030a12148c28d80419aa22b149cc804a807f009c003800d0016006c0fe805f0882140c56280a90a5200de25592870095009e02f8017001a002c01b8d49003611044318026806f017c006800b002e233401a8031180100d602f84b70a06001c006800b0d762b14406850b0aea3542018c05f001600c46b2402f95423bfa013c05f0a06187400590af0ca2012c2d385290a1e2b148e18d508013260c025400780be1cec006800b000e1d646a88009003607e401c8d5f022e2b12004c0070e76002402f800d001601746008017004e0594686805f001620f46b2402780be0034005801719c6009c1fa80651ac5009e02f82d7002b0fd4466400980be00340058d49000e1d646a887530312029439d8093158a03142858593180203ec04a8811017a044c0488037016205c41a7400780be1cec006800b002e35940498441002a35240178ac50a46001c466879f13261bbc91487ed004d001e02f800b1a920314052873b1aca20240b48c0103e6164c41e8d511a1a1d7c3b28165012a4d0c671834b015e04ac05a800910d2018c108814b000e4a6c265804a805f017c006800b002a352400b8441014a1cec6b28093005e05a4019cc01006620f4686403380be043c04a80e501fa03dc1a48d5101c209ec28481c912861c043de402f80be01140058d49088223344318707204641241fa93d924561bd43b486ad0d5603f47f7903b1e3201040be9138802b017c00b873b001a002c6b2802f002a07f435d88cd180200c61fa8c230496338a00ac05f00621cec0178017014a00340058d6501262b1400a880902d2000c0b5808f180207dc35880c1009a20f46868165038e048c6a880a90b25005602f844110c642bc0258529208a00543b79191007900c602f873b005e005c22080a5001a002c6b28045012a2b1401e803102ca34343f68033119a218c91490af1372012c4cb85290fbd00ce0018377011d00c602f80a50016338c1fa8d63036a07ec001402f80be005c006800b1aca00e44348c0103c220f446680279a1a05940ac401780be00340058093101e083c0528c01002e357c013802f0e761d5c3b384411aa213d428984ed158a1dfc02280d70e0200da017c05f101e02941f48203012a212c7168135012e06240ee402780be003400580171abe203c05283e90c02083c6008d49004e2b1426780e501d2063448d8d50804f017c006800b1a92005c6af8093008a077439d87570ece11046a8807509da009c6b180a5268602543b1873b0eba1dfc38090ad01da) (q (ReplayFast.packedGroup 5 0x5946718ba701260fd46b1810f03fa001407e8d490a123542002c05f0006008c5d38001088205940038009012a0d241a58d65012606d408781fd040a03f407b803b000a35246a880e11276264c30b84a70e8607240e18701016a06cc02884c50ef60a0c01e8209052e0abc73a400980be000c011816519c62e9c04980f90029001e02f8003004600042208ba7012600e46af8c010c1a001c434886b101e518ca3b873b1aa2144c10b8641158a25bc87c89430ef2043a003c05f0006008c6af8001088200f400c80070a3e144c2928d4900123542003c05f000211048b18003007a00640498023174e05946718d651abe1834320896f000a043c00a400580be039407e85951aa1000602f800300462e9c00080391802001495e8d65000e23346118d0d02ca017c0018023174e0b0c003c05f000a4af40018023000200e460080071abd001602f80030046000401c8c011abe00148ba8007800e34340b28064800f017c6b28ba7012602b470d883d0a0617042e3873b0112012c01a80a71a91001602f800300020c34432875703b9000602f800300462e9c1868093289600040028859119a0fd4671803118020294051820e800b017c001802328962e9c0038c0105ae0042000c2d700be000c0118001000e30045d380051199001e02f800300462e9c00d8d490c2e512c0a986bb158a011c5a080c51aa20484003854d009602042e5809d08c6022421b800b014239a2005cded0b9a061c1f7400780be2d044d38f091aae11cc0cd400180be000c011801b289618c45d3830d0126216446683f519c60014600820102a61aec562809b08fa0484052820f036e025418385ff068a17bc0d3821b00fe1e646c4936901e20002002d44b0061000e02f800d0016005c0138037000606240028ac500ba154c600904510b20042002c05f001a002c0028d0d003a45640728006803b017c085800d001600dc001801b1a92005c600801d1aa2113c008400780be003400580370006006c6a480c502160624013815327262d046a88021094e250c901802c800b017c006800b006e000c00d8d49018a042c30b8189004e001c1c680051aa2129c00e8c0102a62d0401089430052226449e84c50e0200ac0729461005b13bc02584650ba6153471c8ef880570624994921106120464322402980be003400580370006006c6a48189000e45bc012c0e50371008606288971276036c8b7939128aa012c0728079086e174c2a6817f2421007619e8af4800b017c0018037001a002c00b8d650136113c6008c231199000e02f800d001600cc56280031a9203142208027002e35940028d5123ba1d0c6b1859302d2) (ReplayFast.packedGroup 3 0x7240bd81328017017c0018023001235941868007158a077439d8095066602940028d0d00ba30040d48d51000211045d38d490c2e1424253800b1abe19042b680f50b3625bc4b880e50096433c49e822903de09dc9ff839b00e60ed404f815106ea15a2005c05f0006008c0048d6501260c340038ac5014a4d0c0ee873b1a9200f46a88005000211045d380f9119a1684005804b230e4394009806b0259002e253850908ce1b5c440400980be000c0118007158a01746008d51000a343400084410f662e9a003c05f000600040038440800b017c00084410006008c0028ac5000f0c4c01e400580be000c01180010882))) (q (ReplayFast.packedGroup 2 0x14b43719068801b3bf406080a503b21cf40b7400b80060014003830d0ec61d9c116400980be001c0018023000a34340008441174e0c3401c8d5f180206a40048d650ece550c2db800b0a060262005c767004a15b2004c83d0eea02b2003c05f0006008c0048d65000e2b140008093001607f406b800f10d6) (q (ReplayFast.packedGroup 1 0x1aec00c803c800b017c00480070006008c0028d0d000211045d3830d03e6002c6b28407242a20f4321893b0e761dd43b98771085600346a4801f0a5e) (ReplayFast.packedGroup 0 0x17c001802300020014600400180be002400180010882)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38337 : (runProg 6 (evenMask 217) (s38337,get4 s38337 0) p38337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h64 h78 h84 h87 h93 h95 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3119 45),(R (R Z7467 u64 64) u95 95),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4318 u22 22),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1578,(R (R Z5274 u60 60) u124 124),Z1578,Z1578⟩,⟨(R u109 Z2326 109),(R Z6236 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z159,Z3337,Z159,Z159⟩,⟨(R u87 Z979 87),Z4774,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1853,(R Z5436 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2517 113),(R Z6766 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3572,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u87 Z1195 87) u95 95),(R Z4917 u78 78),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2048,Z5646,Z2048,Z2048⟩,⟨Z2734,(R (R Z7015 u64 64) u95 95),Z2734,Z2734⟩⟩,⟨⟨Z484,Z3773,Z484,Z484⟩,⟨Z1353,(R (R Z5087 u78 78) u84 84),Z1353,Z1353⟩,⟨Z2202,(R (R Z5811 u60 60) u124 124),Z2202,Z2202⟩,⟨(R Z2865 u64 64),(R Z7307 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3201,Z7572,(R u65 Z28 65)⟩,⟨(R Z774 u95 95),(R (R Z4504 u60 60) u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R (R Z1672 u94 94) u95 95),Z5312,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u109 Z2360 109),Z6308,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3399,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1001,(R Z4812 u22 22),Z1001,Z1001⟩,⟨Z1888,(R Z5473 u22 22),Z1888,Z1888⟩,⟨(R u113 Z2549 113),Z6796,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3618,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1231 87),(R Z4951 u84 84),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2064,Z5689,Z2064,Z2064⟩,⟨Z2774,Z7155,Z2774,Z2774⟩⟩,⟨⟨(R u43 Z521 43),Z3847,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1388,(R Z5136 u78 78),Z1388,Z1388⟩,⟨(R u43 Z2225 43),Z5841,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2884,(R Z7336 u16 16),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3242,Z7675,(R u1 Z45 1)⟩,⟨(R Z827 u78 78),(R (R Z4638 u60 60) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1754,(R Z5356 u84 84),Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),Z6476,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3460,Z247,Z247⟩,⟨(R u87 Z1071 87),Z4863,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1965,(R (R (R Z5496 u22 22) u60 60) u124 124),Z1965,Z1965⟩,⟨(R u49 Z2591 49),(R Z6868 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z398,Z3677,Z398,Z398⟩,⟨Z1283,(R (R Z5018 u60 60) u124 124),Z1283,Z1283⟩,⟨Z2086,(R (R Z5758 u60 60) u124 124),Z2086,Z2086⟩,⟨Z2793,Z7196,Z2793,Z2793⟩⟩,⟨⟨(R Z586 u16 16),(R Z3980 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1421,Z1421⟩,⟨(R u43 Z2243 43),Z5862,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2946,(R Z7377 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3311 u124 124),(R Z7762 u64 64),(R u1 Z100 1)⟩,⟨Z907,Z4741,Z907,Z907⟩,⟨Z1781,(R Z5397 u84 84),Z1781,Z1781⟩,⟨(R u49 Z2494 49),Z6717,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3506,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1142 u94 94),(R (R Z4886 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1993,Z5611,Z1993,Z1993⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6920 u16 16),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1318 30),(R (R Z5054 u60 60) u124 124),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5783 u60 60) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2830,Z7255,Z2830,Z2830⟩⟩,⟨⟨Z609,(R (R (R Z4178 u60 60) u78 78) u124 124),Z609,Z609⟩,⟨(R u93 Z1510 93),(R Z5220 u22 22),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2307 45),Z6008,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2994 u124 124),Z7405,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3141 93) 109),(R Z7482 u64 64),(R u1 Z8 1)⟩,⟨(R u30 Z688 30),(R (R (R Z4358 u22 22) u60 60) u124 124),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5289 u60 60) u124 124),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u45 Z2331 45),(R Z6248 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z164,Z3357,Z164,Z164⟩,⟨(R Z986 u84 84),(R Z4789 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1860,(R Z5441 u22 22),Z1860,Z1860⟩,⟨(R u113 Z2521 113),(R Z6773 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z348,Z3582,Z348,Z348⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z4921 u84 84),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2052,(R (R Z5651 u60 60) u124 124),Z2052,Z2052⟩,⟨(R Z2756 u22 22),(R Z7026 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z495,Z3813,Z495,Z495⟩,⟨(R Z1358 u94 94),(R (R Z5094 u22 22) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2206,Z5819,Z2206,Z2206⟩,⟨Z2870,(R Z7314 u16 16),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3208 u94 94),(R Z7642 u64 64),(R u65 Z32 65)⟩,⟨Z809,Z4509,Z809,Z809⟩,⟨(R Z1676 u95 95),(R (R Z5323 u22 22) u84 84),(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6344,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3415,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1005,Z4834,Z1005,Z1005⟩,⟨(R u45 Z1905 45),(R Z5481 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2553 113),Z6819,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z383,Z3633,Z383,Z383⟩,⟨Z1241,(R Z4960 u22 22),Z1241,Z1241⟩,⟨Z2068,Z5693,Z2068,Z2068⟩,⟨Z2778,(R Z7173 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u43 Z531 43),Z3868,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1395,(R Z5158 u78 78),Z1395,Z1395⟩,⟨(R u107 Z2229 107),(R (R Z5847 u60 60) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2890,(R Z7340 u16 16),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3262 u95 95),(R Z7684 u64 64),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4674,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,(R Z5362 u84 84),Z1769,Z1769⟩,⟨Z2477,Z6528,Z2477,Z2477⟩⟩,⟨⟨(R Z270 u22 22),Z3465,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4867,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1973,(R Z5502 u22 22),Z1973,Z1973⟩,⟨(R u113 Z2605 113),Z6872,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z402,Z3684,Z402,Z402⟩,⟨(R u93 Z1292 93),Z5031,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2090,(R (R Z5765 u60 60) u124 124),Z2090,Z2090⟩,⟨(R Z2809 u23 23),(R Z7201 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4040 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,(R Z5195 u84 84),Z1430,Z1430⟩,⟨(R u43 Z2249 43),(R (R Z5869 u60 60) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2968 u60 60),(R Z7383 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3315 u124 124),(R Z7804 u95 95),(R u65 Z117 65)⟩,⟨Z928,Z4747,Z928,Z928⟩,⟨(R u43 Z1801 43),(R Z5404 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2505 49),(R Z6730 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z309,Z3522,Z309,Z309⟩,⟨(R Z1146 u94 94),Z4897,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2008,Z5623,Z2008,Z2008⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6927 u16 16),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z460,Z3737,Z460,Z460⟩,⟨(R u30 Z1324 30),(R Z5065 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5791,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,(R Z7293 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z614,(R Z4191 u84 84),Z614,Z614⟩,⟨(R (R (R u93 Z1516 93) u94 94) u95 95),Z5242,(R (R (R u93 Z1516 93) u94 94) u95 95),(R (R (R u93 Z1516 93) u94 94) u95 95)⟩,⟨(R u45 Z2311 45),Z6056,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,Z7424,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),(R Z7511 u64 64),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),(R (R Z4457 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1627 30),Z5299,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2335 45),(R Z6272 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z176,Z3375,Z176,Z176⟩,⟨Z993,(R Z4800 u22 22),Z993,Z993⟩,⟨Z1873,(R Z5447 u22 22),Z1873,Z1873⟩,⟨(R u49 Z2525 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z359,Z3604,Z359,Z359⟩,⟨Z1219,(R (R Z4934 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2056,Z5674,Z2056,Z2056⟩,⟨Z2762,(R (R Z7060 u16 16) u95 95),Z2762,Z2762⟩⟩,⟨⟨Z505,Z3823,Z505,Z505⟩,⟨Z1362,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),Z1362,Z1362⟩,⟨(R u43 Z2216 43),Z5828,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2875,(R Z7322 u16 16),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3222,(R Z7651 u64 64),(R u1 Z37 1)⟩,⟨Z813,Z4568,Z813,Z813⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5343 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6372 u95 95),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3433,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1009,Z4844,Z1009,Z1009⟩,⟨(R u109 Z1930 109),(R Z5487 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2557 113),Z6833,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z388,Z3641,Z388,Z388⟩,⟨(R Z1253 u84 84),(R Z4964 u22 22),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2078,(R (R Z5699 u60 60) u124 124),Z2078,Z2078⟩,⟨Z2782,(R Z7178 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u107 Z548 107),Z3880,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1411 u95 95),(R (R (R Z5169 u60 60) u78 78) u124 124),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2234 107),(R (R Z5854 u60 60) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2898 49),(R Z7351 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3294,(R Z7732 u64 64),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4700 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1773,(R Z5376 u84 84),Z1773,Z1773⟩,⟨Z2482,(R Z6608 u95 95),Z2482,Z2482⟩⟩,⟨⟨Z283,Z3491,Z283,Z283⟩,⟨Z1125,Z4871,Z1125,Z1125⟩,⟨Z1982,(R (R (R Z5506 u22 22) u60 60) u124 124),Z1982,Z1982⟩,⟨(R u113 Z2616 113),(R Z6885 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3708,Z406,Z406⟩,⟨Z1307,(R (R Z5039 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2094,(R (R Z5771 u60 60) u124 124),Z2094,Z2094⟩,⟨Z2819,(R Z7219 u95 95),Z2819,Z2819⟩⟩,⟨⟨Z597,(R (R Z4130 u22 22) u78 78),Z597,Z597⟩,⟨Z1445,(R Z5201 u84 84),Z1445,Z1445⟩,⟨(R u107 Z2272 107),Z5972,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2978,(R Z7388 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z7835,(R u65 Z127 65)⟩,⟨(R Z932 u84 84),(R (R Z4753 u22 22) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1827 107),(R Z5410 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),(R Z6747 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z328,Z3546,Z328,Z328⟩,⟨(R u87 Z1178 87),(R Z4904 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2020,(R (R Z5635 u60 60) u124 124),Z2020,Z2020⟩,⟨(R u49 Z2693 49),Z6947,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z471,Z3759,Z471,Z471⟩,⟨Z1336,(R (R Z5075 u78 78) u84 84),Z1336,Z1336⟩,⟨Z2175,Z5798,Z2175,Z2175⟩,⟨Z2844,(R Z7297 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z618,(R (R Z4242 u60 60) u124 124),Z618,Z618⟩,⟨(R u30 Z1532 30),Z5251,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2316 109),(R Z6100 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3041 107),Z7434,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u30 Z3176 30),(R (R Z7545 u64 64) u95 95),(R u65 Z23 65)⟩,⟨Z752,Z4492,Z752,Z752⟩,⟨Z1668,(R (R Z5304 u60 60) u124 124),Z1668,Z1668⟩,⟨(R u45 Z2339 45),(R (R Z6289 u16 16) u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z185,Z3393,Z185,Z185⟩,⟨Z997,(R Z4806 u22 22),Z997,Z997⟩,⟨Z1884,(R Z5452 u22 22),Z1884,Z1884⟩,⟨(R u49 Z2529 49),Z6787,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z369,Z3614,Z369,Z369⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z4942 u84 84),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2060,(R (R Z5684 u60 60) u124 124),Z2060,Z2060⟩,⟨Z2770,(R Z7117 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z510 u78 78),Z3830,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1383,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1383,Z1383⟩,⟨(R u43 Z2221 43),(R (R Z5836 u60 60) u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2880,(R (R Z7331 u16 16) u64 64),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3235 u64 64),(R (R Z7666 u64 64) u95 95),(R u1 Z41 1)⟩,⟨Z823,Z4596,Z823,Z823⟩,⟨Z1742,(R Z5348 u84 84),Z1742,Z1742⟩,⟨Z2435,Z6456,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z231 65),Z3451,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4848,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1950,(R Z5492 u22 22),Z1950,Z1950⟩,⟨(R u49 Z2576 49),(R Z6857 u95 95),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z393,Z3660,Z393,Z393⟩,⟨Z1278,(R (R Z4988 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2082,Z5754,Z2082,Z2082⟩,⟨Z2786,(R Z7184 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u107 Z557 107),Z3884,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1415,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1415,Z1415⟩,⟨(R u107 Z2239 107),Z5858,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2928 113),(R Z7360 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z88,Z3304,(R (R Z7747 u64 64) u95 95),Z88⟩,⟨Z898,(R (R Z4724 u60 60) u124 124),Z898,Z898⟩,⟨Z1777,(R Z5384 u84 84),Z1777,Z1777⟩,⟨Z2486,(R Z6672 u64 64),Z2486,Z2486⟩⟩,⟨⟨Z292,Z3500,Z292,Z292⟩,⟨Z1133,Z4878,Z1133,Z1133⟩,⟨Z1989,Z5592,Z1989,Z1989⟩,⟨(R Z2650 u60 60),(R Z6901 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z423 1),Z3716,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u30 Z1312 30),Z5046,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2098,Z5777,Z2098,Z2098⟩,⟨(R u87 Z2823 87),(R Z7237 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z604,(R Z4166 u78 78),Z604,Z604⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5214 u22 22),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),(R Z6000 u95 95),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R (R Z7394 u16 16) u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z141,Z3325,Z141,Z141⟩,⟨(R Z957 u23 23),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1837,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2513 113),Z6758,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z333,Z3555,Z333,Z333⟩,⟨(R u87 Z1186 87),(R Z4912 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2043,(R (R Z5640 u60 60) u124 124),Z2043,Z2043⟩,⟨(R u113 Z2713 113),Z6976,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z477,Z3763,Z477,Z477⟩,⟨Z1343,(R (R Z5083 u78 78) u84 84),Z1343,Z1343⟩,⟨Z2196,Z5805,Z2196,Z2196⟩,⟨Z2853,(R Z7302 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4301 u60 60) u84 84) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),(R (R Z5255 u60 60) u124 124),(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,⟨(R u109 Z2321 109),(R Z6168 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3047 u124 124),Z7448,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3134 109),Z7474,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4338 u22 22),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1579,Z5275,Z1579,Z1579⟩,⟨(R u109 Z2327 109),(R Z6240 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z160,Z3339,Z160,Z160⟩,⟨(R u87 Z980 87),Z4779,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1856,(R Z5437 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R Z6767 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3575,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R (R Z4918 u60 60) u78 78) u124 124),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2049,(R (R Z5647 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2736,Z7023,Z2736,Z2736⟩⟩,⟨⟨Z485,Z3774,Z485,Z485⟩,⟨(R Z1354 u94 94),(R (R Z5089 u22 22) u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2203,(R (R Z5814 u60 60) u124 124),Z2203,Z2203⟩,⟨(R Z2866 u64 64),(R Z7308 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3205,(R Z7577 u64 64),(R u65 Z29 65)⟩,⟨(R Z775 u95 95),Z4505,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R Z5317 u22 22) u84 84),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u109 Z2361 109),Z6312,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3401,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1002,Z4826,Z1002,Z1002⟩,⟨Z1889,(R Z5477 u22 22),Z1889,Z1889⟩,⟨(R u113 Z2550 113),Z6800,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z380,Z3619,Z380,Z380⟩,⟨(R u87 Z1235 87),(R Z4954 u22 22),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2065,(R (R Z5690 u60 60) u124 124),Z2065,Z2065⟩,⟨Z2775,Z7160,Z2775,Z2775⟩⟩,⟨⟨(R u43 Z522 43),Z3854,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1389,(R Z5137 u78 78),Z1389,Z1389⟩,⟨(R u107 Z2226 107),Z5842,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2886,(R Z7337 u16 16),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3258,Z7676,(R u65 Z62 65)⟩,⟨Z828,(R (R Z4640 u60 60) u124 124),Z828,Z828⟩,⟨Z1755,(R Z5358 u84 84),Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),Z6480,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z258,Z3462,Z258,Z258⟩,⟨(R u87 Z1072 87),Z4864,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1966,(R Z5498 u22 22),Z1966,Z1966⟩,⟨(R u113 Z2602 113),Z6869,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z399,Z3680,Z399,Z399⟩,⟨Z1284,Z5019,Z1284,Z1284⟩,⟨Z2087,Z5761,Z2087,Z2087⟩,⟨Z2795,Z7197,Z2795,Z2795⟩⟩,⟨⟨(R Z587 u16 16),(R Z3992 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1424,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1424,Z1424⟩,⟨(R u43 Z2244 43),(R (R Z5863 u60 60) u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2952,(R Z7378 u16 16),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3312 u124 124),(R Z7765 u64 64),(R u1 Z104 1)⟩,⟨(R Z908 u22 22),Z4743,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1782,(R Z5399 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2495 49),Z6719,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3517,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1143 u94 94),(R (R Z4891 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1994,(R (R Z5614 u60 60) u124 124),Z1994,Z1994⟩,⟨(R Z2677 u84 84),(R Z6922 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z449 65),Z3724,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1319 30),(R (R Z5055 u60 60) u124 124),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5786 u60 60) u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2831 87),(R Z7256 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z611,(R (R (R Z4179 u60 60) u78 78) u124 124),Z611,Z611⟩,⟨(R (R (R u93 Z1513 93) u94 94) u95 95),(R Z5221 u22 22),(R (R (R u93 Z1513 93) u94 94) u95 95),(R (R (R u93 Z1513 93) u94 94) u95 95)⟩,⟨(R u45 Z2308 45),Z6012,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2995 u124 124),Z7406,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3143 109),(R Z7488 u64 64),(R u1 Z9 1)⟩,⟨(R Z693 u16 16),(R (R (R Z4359 u22 22) u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1594 u23 23) u29 29),Z5292,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u45 Z2332 45),(R Z6256 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z165,Z3359,Z165,Z165⟩,⟨Z990,(R Z4790 u84 84),Z990,Z990⟩,⟨Z1862,(R Z5442 u22 22),Z1862,Z1862⟩,⟨Z2522,(R Z6774 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z353,Z3598,Z353,Z353⟩,⟨(R (R u87 Z1200 87) u95 95),Z4924,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2053,Z5666,Z2053,Z2053⟩,⟨(R Z2757 u22 22),(R Z7033 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z499,Z3814,Z499,Z499⟩,⟨(R Z1359 u94 94),(R (R Z5095 u22 22) u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2212 43),(R (R Z5820 u60 60) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2871,(R Z7315 u16 16),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3209 u94 94),(R Z7644 u95 95),(R u65 Z34 65)⟩,⟨Z810,Z4511,Z810,Z810⟩,⟨(R Z1677 u94 94),(R (R (R (R Z5324 u22 22) u60 60) u84 84) u124 124),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6348 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3417,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1006,(R (R Z4835 u60 60) u124 124),Z1006,Z1006⟩,⟨(R u109 Z1918 109),(R Z5484 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2554 113),Z6823,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z384,Z3635,Z384,Z384⟩,⟨Z1242,(R Z4961 u22 22),Z1242,Z1242⟩,⟨Z2069,(R (R Z5695 u60 60) u124 124),Z2069,Z2069⟩,⟨Z2779,(R Z7174 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z542 107),Z3873,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1407 u95 95),(R (R (R Z5162 u60 60) u78 78) u124 124),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2230 107),(R (R Z5850 u60 60) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2891,(R Z7341 u16 16),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3263 u95 95),(R Z7686 u64 64),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4676,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R Z5373 u84 84),Z1770,Z1770⟩,⟨Z2478,(R Z6540 u95 95),Z2478,Z2478⟩⟩,⟨⟨(R Z272 u22 22),Z3467,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4868,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1975,(R (R (R Z5503 u22 22) u60 60) u124 124),Z1975,Z1975⟩,⟨(R u113 Z2612 113),(R Z6873 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z403,Z3686,Z403,Z403⟩,⟨(R u93 Z1293 93),Z5032,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2091,Z5768,Z2091,Z2091⟩,⟨Z2815,Z7205,Z2815,Z2815⟩⟩,⟨⟨Z592,(R (R Z4110 u60 60) u124 124),Z592,Z592⟩,⟨(R Z1435 u60 60),(R Z5198 u84 84),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2251 43),(R (R Z5870 u60 60) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2970 u60 60),(R Z7384 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3316 u124 124),(R (R Z7807 u64 64) u95 95),(R u65 Z118 65)⟩,⟨Z929,(R (R Z4748 u60 60) u124 124),Z929,Z929⟩,⟨(R u107 Z1815 107),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),(R Z6732 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z315,Z3524,Z315,Z315⟩,⟨(R Z1147 u94 94),(R (R Z4898 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2012,(R (R Z5629 u60 60) u124 124),Z2012,Z2012⟩,⟨Z2681,(R Z6928 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z463,Z3741,Z463,Z463⟩,⟨(R u30 Z1325 30),(R Z5067 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5792,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z7294 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z615,Z4202,Z615,Z615⟩,⟨(R (R u93 Z1517 93) u94 94),(R (R Z5244 u60 60) u124 124),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 Z2312 45),Z6064,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3011 43),Z7428,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),Z7525,(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R (R Z4458 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1630,(R (R Z5300 u60 60) u124 124),Z1630,Z1630⟩,⟨(R u45 Z2336 45),(R Z6276 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z178,Z3376,Z178,Z178⟩,⟨Z994,(R Z4801 u22 22),Z994,Z994⟩,⟨Z1877,(R Z5448 u22 22),Z1877,Z1877⟩,⟨(R u49 Z2526 49),Z6779,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z363,Z3609,Z363,Z363⟩,⟨Z1220,Z4935,Z1220,Z1220⟩,⟨Z2057,(R (R Z5677 u60 60) u124 124),Z2057,Z2057⟩,⟨Z2764,(R Z7062 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R Z506 u78 78),Z3826,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1365,(R (R Z5100 u22 22) u78 78),Z1365,Z1365⟩,⟨(R u43 Z2217 43),(R (R Z5829 u60 60) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2877,(R Z7325 u16 16),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3226,(R Z7661 u95 95),(R u1 Z38 1)⟩,⟨Z820,(R (R Z4578 u60 60) u124 124),Z820,Z820⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5344 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6384,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3434,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1042,Z4845,Z1042,Z1042⟩,⟨(R u109 Z1931 109),(R Z5488 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z390,Z3652,Z390,Z390⟩,⟨Z1254,(R Z4965 u22 22),Z1254,Z1254⟩,⟨Z2079,(R (R Z5702 u60 60) u124 124),Z2079,Z2079⟩,⟨Z2783,(R Z7181 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z551 107),Z3881,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1412 u95 95),(R Z5170 u78 78),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2235 107),Z5855,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),(R (R Z7354 u16 16) u95 95),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3298,(R Z7743 u95 95),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4710 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,(R Z5377 u84 84),Z1774,Z1774⟩,⟨Z2483,(R Z6612 u95 95),Z2483,Z2483⟩⟩,⟨⟨Z285,Z3493,Z285,Z285⟩,⟨Z1127,Z4872,Z1127,Z1127⟩,⟨Z1985,(R (R (R Z5507 u22 22) u60 60) u124 124),Z1985,Z1985⟩,⟨(R u113 Z2617 113),Z6895,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3710,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1308 30),Z5043,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2095,Z5772,Z2095,Z2095⟩,⟨(R u87 Z2820 87),Z7221,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z599,(R Z4138 u78 78),Z599,Z599⟩,⟨Z1451,(R Z5202 u84 84),Z1451,Z1451⟩,⟨(R u107 Z2273 107),Z5976,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2979,(R Z7389 u16 16),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3321,(R Z7836 u64 64),(R u65 Z128 65)⟩,⟨(R Z933 u84 84),(R Z4758 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1828 107),(R Z5411 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),(R Z6748 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3547,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1180 87),(R (R Z4905 u78 78) u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,Z5636,Z2021,Z2021⟩,⟨(R u49 Z2694 49),Z6954,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z472,Z3760,Z472,Z472⟩,⟨Z1337,(R (R Z5076 u78 78) u84 84),Z1337,Z1337⟩,⟨Z2176,Z5801,Z2176,Z2176⟩,⟨Z2847,(R (R Z7299 u16 16) u95 95),Z2847,Z2847⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4244 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1535 30),Z5252,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u109 Z2317 109),(R Z6108 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3042 107),(R Z7443 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3179 u64 64),Z7552,(R u65 Z24 65)⟩,⟨Z755,(R (R Z4501 u60 60) u124 124),Z755,Z755⟩,⟨Z1669,(R (R Z5307 u60 60) u124 124),Z1669,Z1669⟩,⟨(R u109 Z2356 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3394,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z998,(R Z4809 u22 22),Z998,Z998⟩,⟨Z1885,(R Z5453 u22 22),Z1885,Z1885⟩,⟨(R u49 Z2530 49),Z6788,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3615,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z4946 u84 84),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2061,Z5685,Z2061,Z2061⟩,⟨Z2771,Z7131,Z2771,Z2771⟩⟩,⟨⟨(R Z511 u78 78),Z3831,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1384,(R Z5130 u78 78),Z1384,Z1384⟩,⟨(R u43 Z2222 43),Z5838,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2881,(R Z7332 u16 16),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3236 u64 64),(R Z7672 u64 64),(R u1 Z42 1)⟩,⟨(R Z824 u78 78),Z4600,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1743,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1743,Z1743⟩,⟨(R Z2456 u64 64),(R Z6462 u95 95),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3452,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1067 u22 22) u29 29),Z4859,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1961,(R Z5493 u22 22),Z1961,Z1961⟩,⟨(R u49 Z2579 49),(R (R Z6862 u64 64) u95 95),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z394,Z3671,Z394,Z394⟩,⟨(R Z1279 u29 29),(R (R Z4999 u60 60) u124 124),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2083,Z5755,Z2083,Z2083⟩,⟨Z2787,(R (R Z7187 u16 16) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z558 107),Z3885,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1416,(R Z5181 u78 78),Z1416,Z1416⟩,⟨(R u107 Z2240 107),Z5859,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2934 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3305,Z7754,(R u1 Z89 1)⟩,⟨(R Z904 u22 22),(R (R Z4728 u60 60) u124 124),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1778,(R Z5386 u84 84),Z1778,Z1778⟩,⟨(R u49 Z2490 49),(R Z6688 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3501,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1134,Z4879,Z1134,Z1134⟩,⟨Z1990,Z5593,Z1990,Z1990⟩,⟨Z2660,Z6905,Z2660,Z2660⟩⟩,⟨⟨Z429,Z3718,Z429,Z429⟩,⟨(R u30 Z1313 30),Z5047,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2099,Z5778,Z2099,Z2099⟩,⟨Z2827,Z7238,Z2827,Z2827⟩⟩,⟨⟨Z605,(R Z4167 u78 78),Z605,Z605⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5216 u22 22),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2300 45),Z6005,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,(R (R Z7396 u16 16) u64 64),Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z146,Z3326,Z146,Z146⟩,⟨(R Z958 u23 23),(R Z4766 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1841,(R Z5431 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2514 113),(R Z6763 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3557,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1187 87),(R Z4913 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2044,Z5641,Z2044,Z2044⟩,⟨(R u113 Z2714 113),Z6977,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z3764,Z478,Z478⟩,⟨Z1347,(R (R Z5084 u78 78) u84 84),Z1347,Z1347⟩,⟨Z2197,Z5806,Z2197,Z2197⟩,⟨(R Z2861 u64 64),(R Z7304 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 (R (R Z1543 u22 22) u29 29) 30),Z5269,(R u30 (R (R Z1543 u22 22) u29 29) 30),(R u30 (R (R Z1543 u22 22) u29 29) 30)⟩,⟨(R u109 Z2323 109),(R Z6172 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z7449,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3137 109),Z7475,(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4340 u22 22),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1582,Z5279,Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R Z6244 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z161,Z3352,Z161,Z161⟩,⟨(R u87 Z981 87),(R (R Z4781 u60 60) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1858,(R Z5439 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2519 113),(R Z6769 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3578,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1197 87),(R Z4919 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2050,Z5649,Z2050,Z2050⟩,⟨Z2746,Z7024,Z2746,Z2746⟩⟩,⟨⟨Z488,Z3793,Z488,Z488⟩,⟨(R Z1355 u94 94),(R (R Z5090 u22 22) u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2204,(R (R Z5815 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2867,(R Z7310 u16 16),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3206 u94 94),Z7591,(R u65 Z30 65)⟩,⟨(R Z776 u95 95),Z4507,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R Z5319 u22 22) u84 84),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u109 Z2363 109),(R Z6320 u95 95),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z194,Z3403,Z194,Z194⟩,⟨Z1003,Z4828,Z1003,Z1003⟩,⟨Z1890,(R (R (R Z5478 u22 22) u60 60) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2551 113),Z6801,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z381,Z3620,Z381,Z381⟩,⟨(R u87 Z1236 87),(R Z4957 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2066,Z5691,Z2066,Z2066⟩,⟨Z2776,(R Z7162 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u43 Z525 43),Z3861,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1390,(R Z5151 u78 78),Z1390,Z1390⟩,⟨(R u107 Z2227 107),Z5843,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2888,(R Z7338 u16 16),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3260 u95 95),(R Z7677 u64 64),(R u65 Z63 65)⟩,⟨(R Z829 u78 78),(R (R Z4662 u60 60) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1756,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1756,Z1756⟩,⟨Z2475,Z6484,Z2475,Z2475⟩⟩,⟨⟨Z262,Z3463,Z262,Z262⟩,⟨(R u93 Z1076 93),(R (R Z4865 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1967,(R (R (R Z5500 u22 22) u60 60) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2603 113),Z6870,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z400,Z3682,Z400,Z400⟩,⟨(R u93 Z1286 93),Z5023,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2088,Z5763,Z2088,Z2088⟩,⟨Z2801,Z7198,Z2801,Z2801⟩⟩,⟨⟨(R Z588 u16 16),Z4016,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1425,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1425,Z1425⟩,⟨(R u43 Z2246 43),(R (R Z5866 u60 60) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2963,(R Z7379 u16 16),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3313 u124 124),(R Z7768 u64 64),(R u65 Z115 65)⟩,⟨Z926,Z4745,Z926,Z926⟩,⟨Z1784,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1784,Z1784⟩,⟨(R u49 Z2496 49),Z6725,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3519,Z300,Z300⟩,⟨Z1144,Z4894,Z1144,Z1144⟩,⟨Z1995,Z5619,Z1995,Z1995⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6924 u16 16) u95 95),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z455,Z3733,Z455,Z455⟩,⟨(R u30 Z1320 30),(R (R Z5057 u78 78) u84 84),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5787 u60 60) u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2832 87),Z7272,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z612,(R (R (R Z4180 u60 60) u78 78) u124 124),Z612,Z612⟩,⟨(R (R (R u93 Z1514 93) u94 94) u95 95),Z5237,(R (R (R u93 Z1514 93) u94 94) u95 95),(R (R (R u93 Z1514 93) u94 94) u95 95)⟩,⟨(R u45 Z2309 45),(R Z6028 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2996 u124 124),(R Z7410 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3145 109),Z7502,(R u1 Z12 1)⟩,⟨Z724,(R (R (R Z4360 u22 22) u60 60) u124 124),Z724,Z724⟩,⟨Z1625,(R (R Z5295 u60 60) u124 124),Z1625,Z1625⟩,⟨(R u45 Z2333 45),(R (R Z6264 u16 16) u95 95),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z172,Z3372,Z172,Z172⟩,⟨Z991,(R Z4793 u84 84),Z991,Z991⟩,⟨Z1863,(R Z5445 u22 22),Z1863,Z1863⟩,⟨(R u49 Z2523 49),(R Z6775 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3601,Z354,Z354⟩,⟨Z1201,Z4925,Z1201,Z1201⟩,⟨Z2054,(R (R Z5669 u60 60) u124 124),Z2054,Z2054⟩,⟨(R Z2759 u22 22),Z7047,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z500,Z3817,Z500,Z500⟩,⟨Z1360,(R (R Z5096 u22 22) u78 78),Z1360,Z1360⟩,⟨(R u43 Z2213 43),Z5822,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,(R Z7316 u16 16),Z2873,Z2873⟩⟩⟩,⟨⟨⟨Z35,(R Z3210 u94 94),Z7646,Z35⟩,⟨Z811,Z4512,Z811,Z811⟩,⟨Z1678,(R (R Z5325 u22 22) u84 84),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6356,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3418,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1007,Z4837,Z1007,Z1007⟩,⟨(R u109 Z1924 109),(R (R (R Z5485 u22 22) u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2555 113),Z6824,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z386,Z3637,Z386,Z386⟩,⟨Z1243,(R Z4962 u22 22),Z1243,Z1243⟩,⟨Z2076,Z5696,Z2076,Z2076⟩,⟨Z2780,(R Z7176 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z545 107),Z3874,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1408 u95 95),(R Z5165 u78 78),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2232 107),(R (R Z5851 u60 60) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2892,(R (R Z7342 u16 16) u64 64),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3292,(R Z7687 u64 64),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4684 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,(R Z5374 u84 84),Z1771,Z1771⟩,⟨Z2480,Z6552,Z2480,Z2480⟩⟩,⟨⟨Z276,Z3488,Z276,Z276⟩,⟨Z1122,Z4869,Z1122,Z1122⟩,⟨Z1979,(R Z5504 u22 22),Z1979,Z1979⟩,⟨(R u113 Z2613 113),(R Z6877 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z404,Z3688,Z404,Z404⟩,⟨(R u93 Z1299 93),(R (R Z5033 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2092,Z5769,Z2092,Z2092⟩,⟨(R u87 Z2817 87),Z7209,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z594,(R (R Z4112 u60 60) u124 124),Z594,Z594⟩,⟨Z1440,(R Z5199 u84 84),Z1440,Z1440⟩,⟨(R u107 Z2269 107),(R (R Z5872 u60 60) u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2971,(R Z7385 u16 16),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3317,(R (R Z7811 u64 64) u95 95),(R u65 Z125 65)⟩,⟨(R Z930 u84 84),(R Z4751 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1818 107),(R Z5407 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),Z6742,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z318,Z3525,Z318,Z318⟩,⟨(R u87 Z1175 87),(R (R Z4901 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2017,Z5630,Z2017,Z2017⟩,⟨(R u49 Z2682 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,⟨(R u30 Z1326 30),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5793 u60 60) u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R Z7295 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z616,Z4230,Z616,Z616⟩,⟨(R (R u93 Z1518 93) u95 95),Z5245,(R (R u93 Z1518 93) u95 95),(R (R u93 Z1518 93) u95 95)⟩,⟨(R u109 Z2313 109),(R Z6072 u95 95),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3018 43),Z7429,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z7526,(R u65 Z21 65)⟩,⟨(R Z749 u16 16),(R (R Z4459 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1636 30),Z5301,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2337 45),(R Z6280 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z180,Z3388,Z180,Z180⟩,⟨Z995,(R Z4804 u22 22),Z995,Z995⟩,⟨Z1879,(R Z5450 u22 22),Z1879,Z1879⟩,⟨(R u49 Z2527 49),Z6781,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z365,Z3612,Z365,Z365⟩,⟨Z1221,(R Z4939 u84 84),Z1221,Z1221⟩,⟨Z2058,Z5678,Z2058,Z2058⟩,⟨Z2768,(R Z7065 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R Z507 u78 78),Z3827,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1367,(R (R Z5101 u22 22) u78 78),Z1367,Z1367⟩,⟨(R u43 Z2218 43),(R (R Z5832 u60 60) u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2878,(R Z7326 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3232 u64 64),(R Z7663 u95 95),(R u1 Z39 1)⟩,⟨Z821,(R (R Z4580 u60 60) u124 124),Z821,Z821⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5346 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6400 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3437,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z4846 u60 60) u124 124),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1939,(R Z5490 u22 22),Z1939,Z1939⟩,⟨Z2574,Z6843,Z2574,Z2574⟩⟩,⟨⟨Z391,Z3653,Z391,Z391⟩,⟨(R Z1275 u29 29),Z4981,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2080,(R (R Z5705 u60 60) u124 124),Z2080,Z2080⟩,⟨Z2784,(R Z7182 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u107 Z554 107),Z3882,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1413,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1413,Z1413⟩,⟨(R u107 Z2237 107),Z5856,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2921 113),(R Z7357 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3299,(R Z7744 u95 95),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4712 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1775,Z1775⟩,⟨Z2484,(R (R Z6628 u64 64) u95 95),Z2484,Z2484⟩⟩,⟨⟨Z286,Z3495,Z286,Z286⟩,⟨Z1128,(R (R Z4873 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1986,(R Z5508 u22 22),Z1986,Z1986⟩,⟨Z2628,Z6898,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z411 1),Z3712,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1309,(R (R Z5044 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2096,Z5775,Z2096,Z2096⟩,⟨Z2821,Z7228,Z2821,Z2821⟩⟩,⟨⟨Z602,(R Z4156 u78 78),Z602,Z602⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5203 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2275 107),Z5984,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2982,(R Z7390 u16 16),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3322,(R Z7841 u64 64),(R u65 Z130 65)⟩,⟨Z934,(R Z4759 u78 78),Z934,Z934⟩,⟨(R u107 Z1830 107),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2511 113),Z6750,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z331,Z3550,Z331,Z331⟩,⟨(R u87 Z1181 87),(R (R Z4906 u22 22) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2022,Z5638,Z2022,Z2022⟩,⟨(R u113 Z2708 113),Z6965,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z474,Z3761,Z474,Z474⟩,⟨Z1341,(R (R Z5079 u78 78) u84 84),Z1341,Z1341⟩,⟨Z2177,Z5803,Z2177,Z2177⟩,⟨Z2850,(R Z7300 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u45 Z625 45),Z4252,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 Z1538 30),Z5253,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2319 109),Z6132,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3044 107),(R Z7445 u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3195,(R Z7556 u64 64),(R u65 Z25 65)⟩,⟨Z772,(R (R Z4502 u60 60) u124 124),Z772,Z772⟩,⟨Z1670,(R (R Z5310 u60 60) u124 124),Z1670,Z1670⟩,⟨(R u109 Z2357 109),Z6296,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z189,Z3395,Z189,Z189⟩,⟨Z999,(R (R (R Z4810 u22 22) u60 60) u124 124),Z999,Z999⟩,⟨Z1886,(R Z5465 u22 22),Z1886,Z1886⟩,⟨(R u49 Z2531 49),(R Z6792 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3616,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1229 87),(R Z4947 u84 84),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2062,Z5686,Z2062,Z2062⟩,⟨Z2772,(R Z7146 u95 95),Z2772,Z2772⟩⟩,⟨⟨Z512,Z3842,Z512,Z512⟩,⟨Z1385,(R Z5132 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2223 43),Z5839,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2882,(R Z7333 u16 16),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3237,Z7673,(R u1 Z43 1)⟩,⟨(R Z825 u78 78),(R (R Z4612 u60 60) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1744,(R Z5350 u84 84),Z1744,Z1744⟩,⟨(R Z2457 u16 16),(R Z6464 u95 95),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z239 65),Z3454,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4860,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1962,(R Z5494 u22 22),Z1962,Z1962⟩,⟨(R u49 Z2587 49),Z6863,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z396,Z3672,Z396,Z396⟩,⟨(R Z1280 u29 29),Z5012,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2084,Z5756,Z2084,Z2084⟩,⟨Z2790,Z7191,Z2790,Z2790⟩⟩,⟨⟨Z559,Z3886,Z559,Z559⟩,⟨Z1418,(R Z5182 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2241 107),(R (R Z5860 u60 60) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2937 113),(R (R Z7372 u16 16) u95 95),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3306,Z7755,(R u1 Z91 1)⟩,⟨(R Z905 u22 22),(R Z4733 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1779,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1779,Z1779⟩,⟨(R u49 Z2491 49),(R Z6708 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3503,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1137,(R (R Z4880 u60 60) u124 124),Z1137,Z1137⟩,⟨Z1991,(R (R Z5595 u60 60) u124 124),Z1991,Z1991⟩,⟨Z2666,Z6907,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z437 65),Z3719,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1314 30),(R (R Z5048 u60 60) u124 124),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2100,Z5779,Z2100,Z2100⟩,⟨(R u87 Z2828 87),(R Z7247 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z607,(R Z4168 u78 78),Z607,Z607⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5218 u22 22),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2301 45),Z6006,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2992,Z7399,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z152,Z3327,Z152,Z152⟩,⟨(R Z959 u23 23),(R Z4767 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1849,(R Z5434 u22 22),Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z6764 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3559,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1190 87),(R Z4914 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,Z5642,Z2046,Z2046⟩,⟨(R u113 Z2726 113),Z6980,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z480,Z3765,Z480,Z480⟩,⟨Z1348,(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),Z1348,Z1348⟩,⟨Z2199,Z5807,Z2199,Z2199⟩,⟨(R Z2862 u64 64),(R Z7305 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R (R Z1544 u22 22) u29 29) 30),Z5271,(R u30 (R (R Z1544 u22 22) u29 29) 30),(R u30 (R (R Z1544 u22 22) u29 29) 30)⟩,⟨(R u109 Z2324 109),Z6188,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),Z7451,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3139 109),(R Z7478 u64 64),(R u1 Z7 1)⟩,⟨(R u30 Z679 30),(R (R (R Z4357 u22 22) u60 60) u124 124),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1591,(R (R Z5282 u60 60) u124 124),Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R Z6245 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z162,Z3353,Z162,Z162⟩,⟨Z982,(R Z4787 u84 84),Z982,Z982⟩,⟨Z1859,(R (R (R Z5440 u22 22) u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2520 113),(R Z6772 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3579,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z4920 u78 78),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2051,(R (R Z5650 u60 60) u124 124),Z2051,Z2051⟩,⟨Z2748,Z7025,Z2748,Z2748⟩⟩,⟨⟨Z489,Z3810,Z489,Z489⟩,⟨(R Z1356 u94 94),(R (R Z5093 u22 22) u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2205,Z5818,Z2205,Z2205⟩,⟨Z2868,(R Z7313 u16 16),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3207 u94 94),(R Z7622 u64 64),(R u65 Z31 65)⟩,⟨Z808,Z4508,Z808,Z808⟩,⟨(R (R Z1675 u94 94) u95 95),(R (R Z5321 u22 22) u84 84),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R Z2381 u78 78),Z6332,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u1 Z195 1),Z3412,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1004,Z4831,Z1004,Z1004⟩,⟨(R u45 Z1892 45),(R Z5480 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z382,Z3632,Z382,Z382⟩,⟨(R u87 Z1237 87),(R Z4959 u22 22),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2067,Z5692,Z2067,Z2067⟩,⟨Z2777,Z7164,Z2777,Z2777⟩⟩,⟨⟨(R u43 Z530 43),Z3866,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1394,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1394,Z1394⟩,⟨(R u107 Z2228 107),(R (R Z5844 u60 60) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2889,(R Z7339 u16 16),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3261 u95 95),(R Z7681 u64 64),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4664 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,(R Z5361 u84 84),Z1768,Z1768⟩,⟨Z2476,(R Z6492 u64 64),Z2476,Z2476⟩⟩,⟨⟨(R Z268 u22 22),Z3464,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u93 Z1077 93),Z4866,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1969,(R Z5501 u22 22),Z1969,Z1969⟩,⟨(R u113 Z2604 113),Z6871,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z401,Z3683,Z401,Z401⟩,⟨(R u93 Z1287 93),(R (R Z5026 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2089,Z5764,Z2089,Z2089⟩,⟨Z2804,Z7200,Z2804,Z2804⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4038 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1427,(R Z5192 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2247 43),(R (R Z5867 u60 60) u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2965,(R Z7380 u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3314,(R Z7803 u95 95),(R u65 Z116 65)⟩,⟨Z927,Z4746,Z927,Z927⟩,⟨(R u43 Z1789 43),(R Z5402 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2499 49),Z6726,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z302,Z3521,Z302,Z302⟩,⟨(R Z1145 u94 94),(R (R Z4895 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1996,(R (R Z5622 u60 60) u124 124),Z1996,Z1996⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6926 u16 16),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z459,Z3735,Z459,Z459⟩,⟨Z1322,(R (R Z5058 u22 22) u78 78),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5789,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2833 87),(R Z7282 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z613,(R Z4189 u84 84),Z613,Z613⟩,⟨(R (R (R u93 Z1515 93) u94 94) u95 95),Z5241,(R (R (R u93 Z1515 93) u94 94) u95 95),(R (R (R u93 Z1515 93) u94 94) u95 95)⟩,⟨(R u45 Z2310 45),(R Z6040 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2998 u124 124),Z7417,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3147 93) 109),Z7507,(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4442,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1626 30),Z5298,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2334 45),(R Z6268 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z174,Z3373,Z174,Z174⟩,⟨Z992,(R (R (R Z4796 u60 60) u84 84) u124 124),Z992,Z992⟩,⟨Z1866,(R Z5446 u22 22),Z1866,Z1866⟩,⟨(R u49 Z2524 49),(R Z6776 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z356,Z3602,Z356,Z356⟩,⟨Z1218,Z4931,Z1218,Z1218⟩,⟨Z2055,Z5670,Z2055,Z2055⟩,⟨(R Z2760 u22 22),(R Z7056 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z501,Z3818,Z501,Z501⟩,⟨Z1361,(R (R Z5098 u22 22) u78 78),Z1361,Z1361⟩,⟨(R u43 Z2214 43),(R (R Z5825 u60 60) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2874,(R (R Z7319 u16 16) u64 64),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3211,Z7647,(R u1 Z36 1)⟩,⟨Z812,Z4566,Z812,Z812⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5342 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6364,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3432,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1008,Z4839,Z1008,Z1008⟩,⟨(R u109 Z1925 109),(R Z5486 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2556 113),(R Z6828 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z387,Z3639,Z387,Z387⟩,⟨Z1247,(R (R (R Z4963 u22 22) u60 60) u124 124),Z1247,Z1247⟩,⟨Z2077,Z5697,Z2077,Z2077⟩,⟨Z2781,(R Z7177 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u107 Z547 107),Z3875,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1409 u95 95),(R Z5166 u78 78),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2233 107),Z5853,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,(R Z7343 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3293,(R Z7696 u64 64),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4698 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,(R Z5375 u84 84),Z1772,Z1772⟩,⟨Z2481,(R Z6568 u64 64),Z2481,Z2481⟩⟩,⟨⟨Z277,Z3489,Z277,Z277⟩,⟨Z1124,Z4870,Z1124,Z1124⟩,⟨Z1981,(R Z5505 u22 22),Z1981,Z1981⟩,⟨(R u113 Z2614 113),(R Z6883 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z405,Z3707,Z405,Z405⟩,⟨Z1304,Z5036,Z1304,Z1304⟩,⟨Z2093,Z5770,Z2093,Z2093⟩,⟨Z2818,Z7217,Z2818,Z2818⟩⟩,⟨⟨Z596,(R (R Z4126 u78 78) u84 84),Z596,Z596⟩,⟨Z1442,(R Z5200 u84 84),Z1442,Z1442⟩,⟨(R u107 Z2270 107),(R Z5968 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2972 u60 60),(R (R Z7387 u16 16) u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3318,(R Z7822 u64 64),(R u65 Z126 65)⟩,⟨(R Z931 u84 84),(R (R Z4752 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1819 107),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),Z6745,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3545,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1177 87),(R (R Z4902 u60 60) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,Z5632,Z2018,Z2018⟩,⟨(R u49 Z2688 49),Z6940,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z470,Z3758,Z470,Z470⟩,⟨Z1335,(R Z5071 u78 78),Z1335,Z1335⟩,⟨Z2155,Z5797,Z2155,Z2155⟩,⟨Z2843,(R Z7296 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z617,Z4232,Z617,Z617⟩,⟨(R u30 Z1531 30),Z5246,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2315 109),(R Z6097 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3037 107),(R Z7433 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u30 Z3165 30),(R Z7530 u64 64),(R u65 Z22 65)⟩,⟨Z750,(R (R Z4460 u60 60) u124 124),Z750,Z750⟩,⟨(R (R Z1650 u16 16) u64 64),Z5302,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2338 45),(R Z6284 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z182,Z3392,Z182,Z182⟩,⟨Z996,(R Z4805 u22 22),Z996,Z996⟩,⟨Z1880,(R (R (R Z5451 u22 22) u60 60) u124 124),Z1880,Z1880⟩,⟨(R u49 Z2528 49),Z6783,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z366,Z3613,Z366,Z366⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z4940 u84 84),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2059,Z5679,Z2059,Z2059⟩,⟨Z2769,(R (R Z7067 u16 16) u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z508 u78 78),Z3829,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1371,(R Z5117 u78 78),Z1371,Z1371⟩,⟨(R u43 Z2219 43),(R (R Z5835 u60 60) u124 124),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2879,(R Z7327 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3234 u64 64),(R Z7664 u95 95),(R u1 Z40 1)⟩,⟨Z822,Z4592,Z822,Z822⟩,⟨Z1731,(R Z5347 u84 84),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6454,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3439,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4847,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1943,(R (R (R Z5491 u22 22) u60 60) u124 124),Z1943,Z1943⟩,⟨Z2575,(R Z6847 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z392,Z3654,Z392,Z392⟩,⟨(R Z1276 u29 29),Z4985,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2081,(R (R Z5706 u60 60) u124 124),Z2081,Z2081⟩,⟨Z2785,(R Z7183 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u107 Z556 107),Z3883,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1414,(R Z5176 u78 78),Z1414,Z1414⟩,⟨(R u107 Z2238 107),(R (R Z5857 u60 60) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2924 113),(R Z7358 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z87,Z3300,(R Z7745 u95 95),Z87⟩,⟨Z883,(R (R Z4722 u60 60) u124 124),Z883,Z883⟩,⟨Z1776,(R Z5383 u84 84),Z1776,Z1776⟩,⟨Z2485,Z6629,Z2485,Z2485⟩⟩,⟨⟨Z289,Z3498,Z289,Z289⟩,⟨Z1131,Z4876,Z1131,Z1131⟩,⟨Z1988,Z5588,Z1988,Z1988⟩,⟨Z2647,(R Z6900 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z414 1),Z3715,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,Z5045,Z1311,Z1311⟩,⟨Z2097,(R (R Z5776 u60 60) u124 124),Z2097,Z2097⟩,⟨(R u87 Z2822 87),Z7232,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z603,(R Z4165 u78 78),Z603,Z603⟩,⟨(R Z1462 u124 124),(R (R (R Z5205 u60 60) u84 84) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2277 107),Z5992,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2989,(R (R Z7391 u16 16) u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z139,Z3324,(R Z7848 u64 64),Z139⟩,⟨Z936,(R Z4763 u78 78),Z936,Z936⟩,⟨Z1833,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2512 113),Z6752,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3553,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1184 87),(R Z4911 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2032,Z5639,Z2032,Z2032⟩,⟨(R u113 Z2712 113),Z6975,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z475,Z3762,Z475,Z475⟩,⟨Z1342,(R (R Z5081 u78 78) u84 84),Z1342,Z1342⟩,⟨Z2178,(R (R Z5804 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2852,(R Z7301 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z627 45),(R Z4274 u84 84),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 (R (R Z1540 u22 22) u29 29) 30),Z5254,(R u30 (R (R Z1540 u22 22) u29 29) 30),(R u30 (R (R Z1540 u22 22) u29 29) 30)⟩,⟨(R u109 Z2320 109),(R Z6140 u95 95),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3045 107),Z7447,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3198,(R Z7560 u64 64),(R u65 Z27 65)⟩,⟨(R Z773 u95 95),(R (R Z4503 u60 60) u124 124),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1671,(R (R Z5311 u60 60) u124 124),Z1671,Z1671⟩,⟨(R u109 Z2358 109),Z6304,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3397,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1000,(R Z4811 u22 22),Z1000,Z1000⟩,⟨Z1887,(R (R (R Z5470 u22 22) u60 60) u124 124),Z1887,Z1887⟩,⟨(R u49 Z2532 49),Z6794,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3617,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1230 87),(R (R (R Z4949 u60 60) u84 84) u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2063,Z5687,Z2063,Z2063⟩,⟨Z2773,(R (R Z7151 u64 64) u95 95),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z519 43),Z3845,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1386,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1386,Z1386⟩,⟨(R u43 Z2224 43),(R (R Z5840 u60 60) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2883,(R (R Z7335 u16 16) u95 95),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3238,Z7674,(R u1 Z44 1)⟩,⟨(R Z826 u78 78),Z4624,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1748,(R Z5351 u84 84),Z1748,Z1748⟩,⟨(R (R Z2458 u16 16) u64 64),Z6469,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3458,Z244,Z244⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4861,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1964,(R Z5495 u22 22),Z1964,Z1964⟩,⟨(R u49 Z2588 49),Z6867,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z397,Z3675,Z397,Z397⟩,⟨(R u93 Z1281 93),Z5015,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2085,Z5757,Z2085,Z2085⟩,⟨Z2792,Z7192,Z2792,Z2792⟩⟩,⟨⟨Z565,(R (R Z3962 u60 60) u124 124),Z565,Z565⟩,⟨Z1419,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1419,Z1419⟩,⟨Z2242,(R (R Z5861 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2942,(R (R (R Z7376 u16 16) u64 64) u95 95),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3310,(R Z7758 u64 64),(R u1 Z92 1)⟩,⟨(R Z906 u22 22),(R Z4736 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1780,(R (R (R Z5394 u60 60) u84 84) u124 124),Z1780,Z1780⟩,⟨(R u49 Z2492 49),(R Z6715 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3505,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1140,Z4885,Z1140,Z1140⟩,⟨Z1992,Z5596,Z1992,Z1992⟩,⟨(R Z2675 u124 124),Z6911,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3721,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,(R (R Z5051 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2101,(R (R Z5780 u60 60) u124 124),Z2101,Z2101⟩,⟨(R u87 Z2829 87),Z7252,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z608,(R (R (R Z4177 u60 60) u78 78) u124 124),Z608,Z608⟩,⟨(R u93 Z1509 93),(R (R (R Z5219 u22 22) u60 60) u124 124),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2306 45),Z6007,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2993 u124 124),Z7401,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z158,Z3328,Z158,Z158⟩,⟨(R Z962 u23 23),(R Z4769 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1850,(R Z5435 u22 22),Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R Z6765 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3560,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1193 87),(R Z4915 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,(R (R Z5644 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2731,(R Z6981 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z483,Z3769,Z483,Z483⟩,⟨Z1349,(R (R Z5086 u78 78) u84 84),Z1349,Z1349⟩,⟨Z2201,(R (R Z5808 u60 60) u124 124),Z2201,Z2201⟩,⟨(R Z2864 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 (R Z1545 u22 22) 30),Z5273,(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u109 Z2325 109),(R Z6232 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3117 45),(R Z7452 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38337 ok38337)
