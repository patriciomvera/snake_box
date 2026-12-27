import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s26072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116559171977244) (lf 57349) (lf 57349)) (node (lf 15637733513) (lf 16643981340) (lf 15637733513) (lf 15637733513)) (node (lf 100949364644900102929432590) (lf 1062972119015325738) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641074869) (lf 9002857874867945439268) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 13490004101) (lf 7822104113566684741648) (lf 13490004101) (lf 13490004101)) (node (lf 64324987297813) (lf 1116998268757737518) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 7674512142180183867400) (lf 1827015) (lf 1827015)) (node (lf 139104664527037) (lf 8560136024794692288562) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 44531361882121) (lf 1134986279256850448) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538661785629) (lf 9372062987713613070400) (lf 33538661785629) (lf 33538661785629)) (node (lf 876647) (lf 8707628891700623392780) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 9445795942803289505896) (lf 3277077) (lf 3277077))) (node (node (lf 1269907) (lf 9372080980121890029592) (lf 1269907) (lf 1269907)) (node (lf 15503794375) (lf 1071972719187050508) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 6567806583544469602324) (lf 1925227) (lf 1925227)) (lf 3228009))) (node (node (node (lf 1335435) (lf 1116999920575774750) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 98966650126366) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 1153044112099770418) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783987) (lf 6936741474914936373286) (lf 17114783987) (lf 17114783987))) (node (node (lf 13624270987) (lf 79171279880208) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 9150485879449511854132) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 8707664918298619166728) (lf 8120901657) (lf 8120901657)) (node (lf 140204310388927) (lf 855787287454646328) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403111059) (lf 83569326391320) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956063) (lf 1135023662652194900) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925283) (lf 7231970430594467725324) (lf 1925283) (lf 1925283)) (lf 3195179)) (node (node (lf 2080612369) (lf 112155286667292) (lf 2080612369) (lf 2080612369)) (node (lf 128106595131529) (lf 950362885400789012) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944845590604) (lf 1153002877057695764) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 900827140743299136) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 113260301500446) (lf 61026049777679) (lf 61026049777679)) (node (lf 1745107) (lf 1098994320172548156) (lf 1745107) (lf 1745107)) (node (lf 1153058410315284712) (lf 846770192461004842) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 79174300680324) (lf 9664036880) (lf 79174300680324) (lf 79174300680324)) (node (lf 66524816023605) (lf 9298023804341949300790) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827027) (lf 8707800026287440527368) (lf 1827027) (lf 1827027)) (node (lf 70926620958785) (lf 7674701321951836094524) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 954862087250813074) (lf 1143997876691894296) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1581121) (lf 1004379691844468744) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 9445831921022773657612) (lf 16443580645) (lf 16443580645)) (lf 3375425)) (node (node (lf 6510092313) (lf 1116991671687872540) (lf 6510092313) (lf 6510092313)) (node (lf 59928820162629) (lf 950362886474530852) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485263) (lf 6567806592340562624548) (lf 140203773485263) (lf 140203773485263)) (lf 3473791))) (node (node (node (lf 11208351879) (lf 113260637192270) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579221) (lf 1135006070465789996) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 1071986467847127148) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926889558125) (lf 8707800044979138199594) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 113809185431687) (lf 7822284257551779889168) (lf 113809185431687) (lf 113809185431687)) (node (lf 16845873323) (lf 113262583201856) (lf 16845873323) (lf 16845873323)) (node (lf 8389369941) (lf 738667308461096972) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 8781695117560772362300) (lf 3350935) (lf 3350935))) (node (node (lf 1677893641) (lf 9150449835259330035736) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 1098994316682887176) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 8560136005003482988558) (lf 16040911015) (lf 16040911015)) (lf 3473749)) (node (node (lf 12148056197) (lf 1144019866924613660) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323533) (lf 950362886608748582) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528306159669) (lf 9445534696641506197540) (lf 66528306159669) (lf 66528306159669)) (lf 878307490654584856)))) (node (node (node (node (lf 155659) (lf 1335324) (lf 155659) (lf 155659)) (node (lf 127554490237064) (lf 1144050653250650140) (lf 127554490237064) (lf 127554490237064)) (node (lf 131405532717199) (lf 1153044111562899498) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298276040563618513076) (lf 9445588739837034741796) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13490135177) (lf 9297843639466133225488) (lf 13490135177) (lf 13490135177)) (node (lf 99517816152213) (lf 786478) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 738665109437841416) (lf 1630359) (lf 1630359)) (node (lf 9445872513900345131196) (lf 9445588747533616136242) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9731956877) (lf 139647641436176) (lf 9731956877) (lf 9731956877)) (node (lf 11658900736126696718380) (lf 13422559304) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 106994141370981130044981282) (lf 6936777489418304241676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 4093878285) (lf 819741997224149020) (lf 4093878285) (lf 4093878285)) (node (lf 57729259987013) (lf 950349690858405902) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 9445498659048394145812) (lf 16040960235) (lf 16040960235)) (lf 3178861))) (node (node (node (lf 7158066364012550996100) (lf 1597484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 100066161770526) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750395921) (lf 127557509644344) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781943) (lf 7010609516003201613862) (lf 16577781943) (lf 16577781943))) (node (node (lf 42332338626571) (lf 1143993478645252112) (lf 42332338626571) (lf 42332338626571)) (node (lf 855784546461073558) (lf 116560312827956) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885001) (lf 1062924286098341896) (lf 16711885001) (lf 16711885001)) (node (lf 9445881518900173848766) (lf 1062952873400696888) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 46732801122323) (lf 6641539518842936737816) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216607263) (lf 9372062998708729348180) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876069) (lf 8781496932788888633356) (lf 1876069) (lf 1876069)) (lf 3227955)) (node (node (lf 6509813785) (lf 139646432804892) (lf 6509813785) (lf 6509813785)) (node (lf 8560226109437932765320) (lf 1062965520469164052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 8781505944386189901844) (lf 139104127590605) (lf 139104127590605)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 105564055797824) (lf 11074117765) (lf 11074117765)) (node (lf 30240126951443) (lf 9298113863140357341214) (lf 30240126951443) (lf 30240126951443)) (node (lf 1744981) (lf 1153044112905076798) (lf 1744981) (lf 1744981)) (node (lf 1153058410180968664) (lf 1098971775351849002) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 112159649513604) (lf 79171280027664) (lf 112159649513604) (lf 112159649513604)) (node (lf 11511308769138242404404) (lf 9298059833138968330294) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1728715) (lf 9003074032256896827400) (lf 1728715) (lf 1728715)) (node (lf 141304224751809) (lf 9445588753031174275132) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (node (lf 70922862567481) (lf 950350789967396872) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676933) (lf 738668407972724750) (lf 15906676933) (lf 15906676933)) (lf 3195205)) (node (node (lf 352291) (lf 918834384642424860) (lf 352291) (lf 352291)) (node (lf 100344237589254090412032012) (lf 950367284521107492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877774) (lf 7674611236765148987428) (lf 131407344877774) (lf 131407344877774)) (lf 107212047613968))) (node (node (node (lf 1122313) (lf 1597536) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 116554675683372) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 1153051261945249900) (lf 729159) (lf 729159)) (node (lf 114852675792889672658288700) (lf 9445804915917683802154) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 711647915559436422) (lf 9298023783451228373008) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16845889707) (lf 116561118134336) (lf 16845889707) (lf 16845889707)) (node (lf 16980353237) (lf 8560027917512914272268) (lf 16980353237) (lf 16980353237)) (node (lf 3227913) (lf 9003074060844199149628) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252196339615170568) (lf 109961363914776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 117111747322053) (lf 1004392886252634124) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 8781505941087655018510) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 1368103) (lf 112156629106716) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 1062965521677123622) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528305913909) (lf 936838887815708708) (lf 66528305913909) (lf 66528305913909)) (lf 13087473688)))) (node (node (node (node (lf 1204357) (lf 139651063988252) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 1134993975837818910) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8781650092566125297806) (lf 950367285460631602) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298276040562678857908) (lf 8707908128071660404772) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2885787659) (lf 79167924437008) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460773) (lf 7084369478396991160372) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288981) (lf 6936723444023752441864) (lf 6510288981) (lf 6510288981)) (node (lf 9445872510601273245884) (lf 9445669812326908952626) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 9731940489) (lf 711652306021744664) (lf 9731940489) (lf 9731940489)) (node (lf 16980091061) (lf 954875277631717452) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 855760899175546892) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 105014032031887) (lf 927828389891653660) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535120437257) (lf 1004406080526581774) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 9002812830075578630164) (lf 16846282987) (lf 16846282987)) (lf 3342701))) (node (node (node (lf 2483101701) (lf 1335342) (lf 2483101701) (lf 2483101701)) (node (lf 34637770743847) (lf 7822284265248361283614) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858316945) (lf 134155384815672) (lf 114912858316945) (lf 114912858316945)) (node (lf 70926621122617) (lf 8707709970787567370278) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 42334217805837) (lf 7084261372214724771856) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220062870) (lf 136351522422836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761931) (lf 7674692286165279014920) (lf 761931) (lf 761931)) (node (lf 70927023841377) (lf 1098982770468175928) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 83417800140907063963435012) (lf 9150296712871999160344) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691372703) (lf 1135043453861691488) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258149) (lf 8707800028486463782924) (lf 7047258149) (lf 7047258149)) (lf 3178809)) (node (node (lf 1946361873) (lf 113254932529180) (lf 1946361873) (lf 1946361873)) (node (lf 5302231115) (lf 1153044110086504468) (lf 5302231115) (lf 5302231115)) (node (lf 138554371817676) (lf 8707908119275567382548) (lf 138554371817676) (lf 138554371817676)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 1116999922857476160) (lf 13221798021) (lf 13221798021)) (node (lf 92487031301390908245950482) (lf 1144001175227203614) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974708232082422267924) (lf 1098994320709419076) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980599019) (lf 7674692304856976687146) (lf 16980599019) (lf 16980599019))) (node (node (lf 43432789811215) (lf 7084360451406527102992) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819341491) (lf 9298276005921082507318) (lf 12819341491) (lf 12819341491)) (node (lf 1663131) (lf 6051198665889813790732) (lf 1663131) (lf 1663131)) (node (lf 141304291852480) (lf 8781532987974186729532) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 12282175639) (lf 7527091320773662916632) (lf 12282175639) (lf 12282175639)) (node (lf 17248559295) (lf 950362884595482632) (lf 17248559295) (lf 17248559295)) (node (lf 15369543845) (lf 6936723447322287325198) (lf 15369543845) (lf 15369543845)) (lf 3342661)) (node (node (lf 1400995) (lf 1135007169977434140) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 1044957720103157796) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 801730897383931940) (lf 1990771) (lf 1990771)) (lf 89619862126608))) (node (node (node (lf 9740205143286557491204) (lf 16913031292) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538930286613) (lf 16912449580) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777875) (lf 630578718380752904) (lf 1777875) (lf 1777875)) (node (lf 139105067245757) (lf 936846584397103154) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 927828394254614662) (lf 9150485859658302554128) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1126004373065187498) (lf 12885688384) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778319) (lf 747674507715854348) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 9445795919713545322558) (lf 3178765) (lf 3178765))) (node (node (lf 972861642219094152) (lf 10201333784) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289221) (lf 950357387305697292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361843598311496) (lf 6936714443421567451156) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3490145)) (node (node (lf 12282290311) (lf 116554675683356) (lf 12282290311) (lf 12282290311)) (node (lf 8707854109071898132620) (lf 116009885696042) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 112434676557187076642734132) (lf 1098968476816965668) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 89620801110044)))) (node (node (node (node (lf 1204359) (lf 878307491057238046) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 10603577374) (lf 15771984011) (lf 15771984011)) (node (lf 44535523156041) (lf 1062972119552196658) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130803) (lf 9445795905419894161444) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476770955) (lf 900799095143366672) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319574692) (lf 7379562419573154644020) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288969) (lf 7674611221371986198536) (lf 6510288969) (lf 6510288969)) (node (lf 115457138711704186634616894) (lf 9003074055346641010738) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3422724115) (lf 864774695634042904) (lf 3422724115) (lf 3422724115)) (node (lf 35738356211759) (lf 13825212494) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892547) (lf 1062926485121597452) (lf 1892547) (lf 1892547)) (lf 3260711)) (node (node (lf 999903581552459918) (lf 1116979577059786780) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455614601) (lf 950349691261059092) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 882786895388934164) (lf 15772246187) (lf 15772246187)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 98966986031156) (lf 4630618117) (lf 4630618117)) (node (lf 61027123585067) (lf 109961766567966) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912791199888) (lf 1044951124644003900) (lf 114912791199888) (lf 114912791199888)) (node (lf 113643491687329514818043960) (lf 801734195918815274) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 81000834017453136196747268) (lf 9150296708473952649232) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35737953558553) (lf 7600923349557583544374) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 9445579717244617195528) (lf 1810643) (lf 1810643)) (node (lf 70927023611969) (lf 1062977062656868408) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 117108257235077) (lf 864774695634173976) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325175) (lf 139654620758136) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 9445777877827245113356) (lf 7852564549) (lf 7852564549)) (lf 3178813)) (node (node (lf 6509797393) (lf 864790088797028380) (lf 6509797393) (lf 6509797393)) (node (lf 15772278987) (lf 950357388916310052) (lf 15772278987) (lf 15772278987)) (node (lf 69826438094895) (lf 6567788577942053109796) (lf 69826438094895) (lf 69826438094895)) (lf 3359103))) (node (node (node (lf 2617368583) (lf 109964249792584) (lf 2617368583) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 9298275992726942973982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206549) (lf 1062977069569114216) (lf 134705007206549) (lf 134705007206549)) (node (lf 2089211) (lf 9002857878166480322602) (lf 2089211) (lf 2089211))) (node (node (lf 81605370723237347941498886) (lf 9371765723749927010320) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685041835) (lf 7822338327135587500096) (lf 12685041835) (lf 12685041835)) (node (lf 6510321741) (lf 8781316788803793485836) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 8707800054874742849596) (lf 3219847) (lf 3219847))) (node (node (lf 12282224791) (lf 7379562404179991855128) (lf 12282224791) (lf 12282224791)) (node (lf 1614019) (lf 1044951121154342920) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 846754799298215950) (lf 7449927719) (lf 7449927719)) (lf 3244369)) (node (node (lf 10773348927599370608674) (lf 954868679756480540) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 130306155323589) (lf 1099000915631702052) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880243) (lf 7674647265562168016932) (lf 16577880243) (lf 16577880243)) (lf 89620398440472))) (node (node (node (lf 10268778631) (lf 684626310076760080) (lf 10268778631) (lf 10268778631)) (node (lf 64325255864341) (lf 864791188308672558) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777815) (lf 6936615357632695353352) (lf 1777815) (lf 1777815)) (node (lf 141304224653533) (lf 1153019369732112434) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 44531361898509) (lf 113259361976336) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004372394033306) (lf 136352327729216) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1826975) (lf 765688906225369100) (lf 1826975) (lf 1826975)) (node (lf 3162383) (lf 9445831951809099235396) (lf 3162383) (lf 3162383))) (node (node (lf 118757524668552) (lf 138548666662936) (lf 118757524668552) (lf 118757524668552)) (node (lf 8412670170696942895236) (lf 950373879980359692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016101) (lf 8781388850795878055956) (lf 16712016101) (lf 16712016101)) (lf 3309923)) (node (node (lf 1368229) (lf 786460) (lf 1368229) (lf 1368229)) (node (lf 61028331806735) (lf 950367284923760682) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104933028069) (lf 7674692301558441803812) (lf 139104933028069) (lf 139104933028069)) (lf 105564055535644))))) (node (node (node (node (node (lf 90117) (lf 116561319460892) (lf 90117) (lf 90117)) (node (lf 1351817) (lf 16912449564) (lf 1351817) (lf 1351817)) (node (lf 114912858300559) (lf 1071972721200316458) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461525) (lf 9445579732637779984420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268844169) (lf 684626314640162832) (lf 10268844169) (lf 10268844169)) (node (lf 93091568025198314593222676) (lf 1135012667535654958) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2023647) (lf 8707529810309797806088) (lf 2023647) (lf 2023647)) (node (lf 139104664395965) (lf 8707709977384637136946) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5435957261) (lf 1143993478645809168) (lf 5435957261) (lf 5435957261)) (node (lf 68723570810925) (lf 9372081002112122585152) (lf 68723570810925) (lf 68723570810925)) (node (lf 942183) (lf 9002776796880513089548) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 9445831973799331790956) (lf 3375385) (lf 3375385))) (node (node (lf 1269899) (lf 86864371630108) (lf 1269899) (lf 1269899)) (node (lf 15503843527) (lf 1098994316951322636) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 765693304271880212) (lf 7449976939) (lf 7449976939)) (lf 3260777))) (node (node (node (lf 1597579) (lf 10939531308) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 9150395795362336374814) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412305) (lf 116011093688376) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 9445498668943998795814) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476885643) (lf 9663905808) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930791) (lf 9150503893848021368884) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368585) (lf 9002812823478508863496) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099734106334) (lf 882808885621522488) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013723795) (lf 10200776728) (lf 12013723795) (lf 12013723795)) (node (lf 34638307647519) (lf 136353669906516) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990851) (lf 7674692288364302270476) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 4362330141) (lf 6442811420) (lf 4362330141) (lf 4362330141)) (node (lf 128107132035209) (lf 950367283447365652) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 8707709960891962720276) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3375481))) (node (node (node (lf 11074084997) (lf 918841539252813888) (lf 11074084997) (lf 11074084997)) (node (lf 61027123585039) (lf 9298086841542593069086) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728707) (lf 1153037515701092412) (lf 1728707) (lf 1728707)) (node (lf 1153058410315284696) (lf 882798990016839722) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 918813498284261508) (lf 1143993478645383184) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524279119897) (lf 9371810780636921724982) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827019) (lf 8781587002582412951560) (lf 1827019) (lf 1827019)) (node (lf 141304359002361) (lf 8560145037491505184828) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7822230218758660702340) (lf 6715425574329711493144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738356260921) (lf 950340894362599432) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241477) (lf 6936642382528994508814) (lf 15638241477) (lf 15638241477)) (lf 3522881)) (node (node (lf 6510092305) (lf 1135006070465789980) (lf 6510092305) (lf 6510092305)) (node (lf 44535388872717) (lf 1004406082002976804) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452495) (lf 765702100364902436) (lf 140203773452495) (lf 140203773452495)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 113262784675918) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864371) (lf 12885426220) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 1099008065611399276) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926889558077) (lf 9445777894319919530026) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 113810124972175) (lf 864770299735310352) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819259563) (lf 9150512907644345892928) (lf 12819259563) (lf 12819259563)) (node (lf 6241820701) (lf 6936714439023520940044) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 9003056046445689634876) (lf 3547567) (lf 3547567))) (node (node (lf 3825410069) (lf 9298023787849274884120) (lf 3825410069) (lf 3825410069)) (node (lf 97926681079912863791333380) (lf 1153037512211431432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 8707709957593427836942) (lf 16577781927) (lf 16577781927)) (lf 3490133)) (node (node (lf 15369412773) (lf 918844280247222300) (lf 15369412773) (lf 15369412773)) (node (lf 130306960629957) (lf 1004406082137194534) (lf 130306960629957) (lf 130306960629957)) (node (lf 64329148440629) (lf 846766893926121508) (lf 64329148440629) (lf 64329148440629)) (lf 927848735823216664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1144052852273938460) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 116010422566962) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298276040563618382004) (lf 8707800041680603316260) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7379382255801213173892) (lf 9371630615761105649680) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702322573477) (lf 16643981358) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023575) (lf 6936714436824497684488) (lf 2023575) (lf 2023575)) (node (lf 9445872513900345000124) (lf 8707746006181656166450) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 114908697059469) (lf 9298275985030361579536) (lf 114908697059469) (lf 114908697059469)) (node (lf 11658900736126696718364) (lf 136352864600136) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1892581) (lf 8707664920497642422284) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 33537050976269) (lf 864777994168942620) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 1004392886386851854) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 801722101290909716) (lf 16846266603) (lf 16846266603)) (lf 3195245))) (node (node (node (lf 1089541) (lf 107215269134382) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 9371765731446508404766) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750363153) (lf 129756532932664) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372063017957968363702) (lf 7231970444888118886438) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 24740957921293) (lf 711647908914774032) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974220161190) (lf 12080382004) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564270233) (lf 1152996279987929096) (lf 14564270233) (lf 14564270233)) (node (lf 9408965512754617893054) (lf 1071960072789655608) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 46731190542357) (lf 7084261376612771282968) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575607) (lf 16643981408) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 9445579719443640451084) (lf 7315726437) (lf 7315726437)) (lf 3277107)) (node (node (lf 4362330129) (lf 98959536537628) (lf 4362330129) (lf 4362330129)) (node (lf 8560262138234951729288) (lf 1071972719723921428) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1135037413930598604) (lf 9002866873271107174420) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 107215269396544) (lf 13221601413) (lf 13221601413)) (node (lf 63225610018867) (lf 10603986974) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135043605) (lf 950373883738456132) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523849851) (lf 1153014971685601322) (lf 8523849851) (lf 8523849851))) (node (node (lf 112159850864772) (lf 9664053264) (lf 112159850864772) (lf 112159850864772)) (node (lf 11511308765289750364184) (lf 9298077847537477845046) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 2056403) (lf 9445795890026731372552) (lf 2056403) (lf 2056403)) (node (lf 141304291885304) (lf 7674728343549600366652) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10268893331) (lf 9150395792063801491480) (lf 10268893331) (lf 10268893331)) (node (lf 8657575993) (lf 950352988990685192) (lf 8657575993) (lf 8657575993)) (node (lf 15906676901) (lf 6936714440123032567822) (lf 15906676901) (lf 15906676901)) (lf 3227973)) (node (node (lf 417827) (lf 100062001020956) (lf 417827) (lf 417827)) (node (lf 114912724082885) (lf 950373881590972452) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663182) (lf 8707628904894762926116) (lf 139654017663182) (lf 139654017663182)) (lf 878288798419763216))) (node (node (node (lf 9739988966106397196292) (lf 136352529055840) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64324987412517) (lf 786476) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 1153052361456877678) (lf 974937) (lf 974937)) (node (lf 114852675792886373586534460) (lf 9445831937515448074282) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 927820697673220230) (lf 9371810759746200797200) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12013887643) (lf 9150539929242110165056) (lf 12013887643) (lf 12013887643)) (node (lf 16980353229) (lf 8707601870102859120652) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 9445795918614033694780) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 7822338305145354944536) (lf 84122774184073) (lf 84122774184073)) (node (lf 112713432342661) (lf 950350790235832332) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621361843598311524) (lf 6272631656766815633428) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375457)) (node (node (lf 10847144912193109418018) (lf 13690830876) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8707854109071898132676) (lf 1098994318696153126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329169461) (lf 1044925280483213348) (lf 68727329169461) (lf 68727329169461)) (lf 1116999920173121560)))) (node (node (node (node (lf 1335429) (lf 107212987285534) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1144001175226777630) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125265038) (lf 950373882530496562) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523817079) (lf 9003056033251550101540) (lf 8523817079) (lf 8523817079))) (node (node (lf 2885804043) (lf 810727101253779472) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460757) (lf 7527091336166825705524) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385289) (lf 7674593206973476683784) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 8707908135768241799218) (lf 2089087) (lf 2089087))) (node (node (lf 14026940557) (lf 83565836730392) (lf 14026940557) (lf 14026940557)) (node (lf 139101174472885) (lf 13690994764) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876131) (lf 882782497342423052) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 105014031999119) (lf 954849988058529820) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259970569) (lf 1062965520066510862) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 9445534687845413175316) (lf 16040943819) (lf 16040943819)) (lf 3162479))) (node (node (node (lf 4630585349) (lf 1597486) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 864777996316704798) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858284177) (lf 140751649374264) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528306077753) (lf 8781496947082539794470) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 80999653353768227677749252) (lf 7822131135164449013776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 8560136001704948105224) (lf 1007709) (lf 1007709)) (node (lf 70927023841345) (lf 1153025966801928248) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99516071190675) (lf 9371657641756916432920) (lf 99516071190675) (lf 99516071190675)) (node (lf 140200686117047) (lf 1144050653250650208) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852630117) (lf 9445669791436188024844) (lf 7852630117) (lf 7852630117)) (lf 3211577)) (node (node (lf 4362313753) (lf 6442827804) (lf 4362313753) (lf 4362313753)) (node (lf 13893214411) (lf 950350791846445092) (lf 13893214411) (lf 13893214411)) (node (lf 1135037413930598604) (lf 9003074038853966594068) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3416479))) (node (node (node (lf 1105927) (lf 1135014321366990912) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 136350046027806) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771141) (lf 1062965524495695952) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072827) (lf 8560136020396645777450) (lf 2072827) (lf 2072827))) (node (node (lf 43433863667727) (lf 810727104206766096) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819341483) (lf 109964048269376) (lf 12819341483) (lf 12819341483)) (node (lf 2056347) (lf 6567707499954620760076) (lf 2056347) (lf 2056347)) (node (lf 141304157634752) (lf 9002893916859104002108) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 10671546515) (lf 100065759117336) (lf 10671546515) (lf 10671546515)) (node (lf 17248559293) (lf 950367282642059272) (lf 17248559293) (lf 17248559293)) (node (lf 9003074085041038983332) (lf 6936741461720796839950) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357)) (node (node (lf 1466531) (lf 1144014369366392860) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 1062965521542905892) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852679219) (lf 6936777502612443775012) (lf 7852679219) (lf 7852679219)) (lf 107212048171024))) (node (node (node (lf 9740205143287027277830) (lf 17047249022) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64325524332597) (lf 17046683692) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827033) (lf 6936606350433440595976) (lf 1827033) (lf 1827033)) (node (lf 139105067180221) (lf 1044932977064607794) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1187857) (lf 918813495263854608) (lf 1187857) (lf 1187857)) (node (lf 1126004373065187482) (lf 1116998268757999680) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1040479) (lf 6936723446222775697420) (lf 1040479) (lf 1040479)) (node (lf 3195149) (lf 9445831948510564352062) (lf 3195149) (lf 3195149))) (node (node (lf 118757524684948) (lf 1116976278525444120) (lf 118757524684948) (lf 118757524684948)) (node (lf 8412670172896167502018) (lf 116007872430092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621361843598295112) (lf 7010501419716539875348) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3514795)) (node (node (lf 15503646887) (lf 14227767324) (lf 15503646887) (lf 15503646887)) (node (lf 8707854107422429315212) (lf 950362886877184042) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104933028083) (lf 1153011673150717988) (lf 139104933028083) (lf 139104933028083)) (lf 107212987154460)))) (node (node (node (node (lf 1335431) (lf 927848736225869854) (lf 1335431) (lf 1335431)) (node (lf 128654337392778) (lf 1144001175226794014) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750412365) (lf 1098994319501459506) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114800375) (lf 9445804912619148918820) (lf 17114800375) (lf 17114800375))) (node (node (lf 13624254603) (lf 918813493921284112) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319459988) (lf 7600923348458071916596) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120967257) (lf 9445498652451324379144) (lf 8120967257) (lf 8120967257)) (node (lf 115457138711701987074490430) (lf 9445795913116475555890) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10134659219) (lf 900803493189877784) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 136353267253326) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892515) (lf 1098955282677432332) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 999903581552427150) (lf 1134993975837704220) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128107132035269) (lf 950350790772703252) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 936830091722686484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178869))) (node (node (node (lf 2483200005) (lf 878307492667850806) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810447) (lf 7822338308443889827870) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912791167120) (lf 1062965523153518652) (lf 114912791167120) (lf 114912791167120)) (node (lf 141303956283625) (lf 6936777505910978658346) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 81000834017453136398098436) (lf 9297870661063897497616) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 66524816023607) (lf 864791190456238134) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810635) (lf 7674701293364533772296) (lf 1810635) (lf 1810635)) (node (lf 70926889590881) (lf 1099008059235991608) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 117110136316053) (lf 83569326522392) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325151) (lf 139654889193596) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 9003074034455920082956) (lf 7852564517) (lf 7852564517)) (lf 3195197)) (node (node (lf 6510092317) (lf 918833285130780700) (lf 6510092317) (lf 6510092317)) (node (lf 13893197963) (lf 1004400584444756004) (lf 13893197963) (lf 13893197963)) (node (lf 13503584176538450182222) (lf 747687701855387684) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 1135017070347386952) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 105557411610668) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1062977070374420584) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 9445579735936314867754) (lf 2056435) (lf 2056435))) (node (node (lf 87420906365067) (lf 7379562399781945344016) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685041819) (lf 918839883542921280) (lf 12685041819) (lf 12685041819)) (node (lf 8389402717) (lf 9002677717688710758412) (lf 8389402717) (lf 8389402717)) (node (lf 3252619) (lf 8781587031169715273788) (lf 3252619) (lf 3252619))) (node (node (lf 12282159239) (lf 7822284261949826400280) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 1062965519663857672) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1098956382189060110) (lf 16040927463) (lf 16040927463)) (lf 3375445)) (node (node (lf 10773348923200854310916) (lf 105559559241756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 1153037514090479652) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846315699) (lf 8707664933691781955620) (lf 16846315699) (lf 16846315699)) (lf 107212584484888))) (node (node (node (lf 110511187370119) (lf 5829855753602429288464) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538661720085) (lf 100062001020974) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728711) (lf 7674485120582419595272) (lf 1728711) (lf 1728711)) (node (lf 141304224653501) (lf 7010609522600271380530) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1140973577) (lf 954842292282884112) (lf 1140973577) (lf 1140973577)) (node (lf 1548349) (lf 138551351017536) (lf 1548349) (lf 1548349)) (node (lf 8657838161) (lf 6936741460621285212172) (lf 8657838161) (lf 8657838161)) (node (lf 3244303) (lf 9445795929609149972560) (lf 3244303) (lf 3244303))) (node (node (lf 10671579283) (lf 139648178307096) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 1044951121422778380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 9002749779680795328532) (lf 15638241481) (lf 15638241481)) (lf 3342691)) (node (node (lf 15637733541) (lf 136347495694364) (lf 15637733541) (lf 15637733541)) (node (lf 100949364644900102929465414) (lf 950373881993625642) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104933028053) (lf 8560136017098110894116) (lf 139104933028053) (lf 139104933028053)) (lf 107215269134364))))) (node (node (node (node (node (lf 90119) (lf 10939531292) (lf 90119) (lf 90119)) (node (lf 1908901) (lf 17046683676) (lf 1908901) (lf 1908901)) (node (lf 131405666967695) (lf 1098994318964588586) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664330421) (lf 8707718976887310499876) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915996995749) (lf 13690830894) (lf 103915996995749) (lf 103915996995749)) (node (lf 1826967) (lf 9445399573259522048008) (lf 1826967) (lf 1826967)) (node (lf 139104127525053) (lf 9002857882564526833714) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5435957257) (lf 136349106503696) (lf 5435957257) (lf 5435957257)) (node (lf 68723570745373) (lf 112163608428616) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 9445498654650347634700) (lf 942187) (lf 942187)) (node (lf 3522841) (lf 9445831974898843418734) (lf 3522841) (lf 3522841))) (node (node (lf 1946329101) (lf 86864505847836) (lf 1946329101) (lf 1946329101)) (node (lf 13893165191) (lf 1153037512479866892) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 6936741465019331723284) (lf 7315742763) (lf 7315742763)) (lf 3309929))) (node (node (node (lf 1335443) (lf 13087014956) (lf 1335443) (lf 1335443)) (node (lf 59927477723179) (lf 9297969747952281223198) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750395977) (lf 116011630624824) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 846767993437749286) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624500363) (lf 1116971880478375952) (lf 13624500363) (lf 13624500363)) (node (lf 105015642841255) (lf 927840485727911988) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 846751500763332616) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 936852081955274808) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7748434236364146507923) (lf 1116976278524887064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216672815) (lf 138552693194836) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990819) (lf 8560136003903971360780) (lf 1990819) (lf 1990819)) (lf 3162419)) (node (node (lf 6509813789) (lf 360476) (lf 6509813789) (lf 6509813789)) (node (lf 8560262142083443769540) (lf 950373880517230612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110016824868412175078228012) (lf 9002857866071852417044) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3408249))) (node (node (node (lf 13221568645) (lf 927848738507571264) (lf 13221568645) (lf 13221568645)) (node (lf 1581201) (lf 116558836432926) (lf 1581201) (lf 1581201)) (node (lf 1990867) (lf 1153044112770859068) (lf 1990867) (lf 1990867)) (node (lf 1121531563521933528) (lf 1044928579018096682) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 918813498284261508) (lf 819734300642885648) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524816023577) (lf 7527172402059630149686) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056415) (lf 9002947931467330224136) (lf 2056415) (lf 2056415)) (node (lf 141304359002305) (lf 8707718990081450033212) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 954862087049461892) (lf 7084360455804573614104) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592313) (lf 950349690455752712) (lf 4362592313) (lf 4362592313)) (node (lf 15638241445) (lf 9002677718788222386190) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 303139) (lf 864791188308672540) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 950363985986175012) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983758) (lf 6936741473815424745508) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3539327))) (node (node (node (lf 13356032135) (lf 116561319559252) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834789) (lf 13690830892) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002017000365523092) (lf 1099008066416705644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366077) (lf 9003074050948594499626) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 113810124955787) (lf 105562780467216) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819259547) (lf 9298086860234290741312) (lf 12819259547) (lf 12819259547)) (node (lf 8389369885) (lf 7010501415318493364236) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 9445777904215524180028) (lf 3178761) (lf 3178761))) (node (node (lf 31337759285257) (lf 7527172385566955733016) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 950340894631034892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 8781496933888400261134) (lf 15503777959) (lf 15503777959)) (lf 3539285)) (node (node (lf 15369281669) (lf 13422362652) (lf 15369281669) (lf 15369281669)) (node (lf 121509793800333) (lf 950373881725190182) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867093) (lf 855774093315080228) (lf 68727597867093) (lf 68727597867093)) (lf 89620398997528)))) (node (node (node (node (lf 1106053) (lf 136352529055772) (lf 1106053) (lf 1106053)) (node (lf 25841543503883) (lf 86867861405726) (lf 25841543503883) (lf 25841543503883)) (node (lf 8781650092566125297862) (lf 122607492333618) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150688575524852891828) (lf 9002947946860493013028) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1138699) (lf 711647907975233552) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 16912449582) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002143725928598) (lf 8707601867903835865096) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445872513899808129212) (lf 9002893911361545863218) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 9731956873) (lf 9372062961325334003728) (lf 9731956873) (lf 9731956873)) (node (lf 12953559221) (lf 138551887888456) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 9002812825677532119052) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 4228112399) (lf 900806791724777500) (lf 4228112399) (lf 4228112399)) (node (lf 57729259986953) (lf 950352989393338382) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 7674647256766074994708) (lf 15906726091) (lf 15906726091)) (lf 3244397))) (node (node (node (lf 872488965) (lf 10939531310) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 7379562407478526738462) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396576851988690042896) (lf 129757338239032) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 7674692302657953431590) (lf 2039929) (lf 2039929))) (node (node (lf 42333143965709) (lf 711647909048991760) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989974220161174) (lf 1116991671688233012) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711884953) (lf 7010609499510527197192) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 1098981670956531768) (lf 2105473) (lf 2105473))) (node (node (lf 46732801155093) (lf 711652310450946072) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575583) (lf 16912449632) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 8707718963693170966540) (lf 7852597349) (lf 7852597349)) (lf 3326259)) (node (node (lf 6509813777) (lf 100059182383132) (lf 6509813777) (lf 6509813777)) (node (lf 8560262142083443769480) (lf 1098994317488193556) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 138554371817700) (lf 9445588731040941719572) (lf 138554371817700) (lf 138554371817700)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (node (lf 11289650596080848748562) (lf 1116979577060327454) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 102762974726248130400632900) (lf 1044951125180874820) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114833147) (lf 7010609518202224869418) (lf 17114833147) (lf 17114833147))) (node (node (lf 1171471) (lf 1116971880478523408) (lf 1171471) (lf 1171471)) (node (lf 11511308769138242404376) (lf 9150539923744552026166) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1728667) (lf 9445831918823750402056) (lf 1728667) (lf 1728667)) (node (lf 1157564759124410560) (lf 8560172059089269456956) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 10671562903) (lf 7084369463003828371480) (lf 10671562903) (lf 10671562903)) (node (lf 11806492703664705601592) (lf 950357387037261832) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 8707601871202370748430) (lf 16443547845) (lf 16443547845)) (lf 3260741)) (node (node (lf 1351843) (lf 12214255644) (lf 1351843) (lf 1351843)) (node (lf 130306155323595) (lf 1004417077119418404) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017630414) (lf 9002776810074652622884) (lf 139654017630414) (lf 139654017630414)) (lf 107212047761424))) (node (node (node (lf 79791760533807327459983364) (lf 138551552344160) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 64324987412501) (lf 138546787385388) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 1153055659186454644) (lf 974919) (lf 974919)) (node (lf 141304224768189) (lf 846774590507515954) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 927828394321764490) (lf 7527172381168909221904) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16845791403) (lf 9298113881832055013440) (lf 16845791403) (lf 16845791403)) (node (lf 138553297895628) (lf 9002749775282748817420) (lf 138553297895628) (lf 138553297895628)) (node (lf 3293449) (lf 9445804925813288452156) (lf 3293449) (lf 3293449))) (node (node (lf 119307280490633) (lf 112160387203096) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111478853765) (lf 950352989259120652) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621353597059760200) (lf 6567779561946705330196) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408225)) (node (node (lf 10847144907794593103878) (lf 1117004865827602460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8117504253868195217548) (lf 1153037514224697382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 112434676557187077582389300) (lf 1062939679261130788) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 1135014318682636312)))) (node (node (node (node (lf 1597573) (lf 810737553727979550) (lf 1597573) (lf 1597573)) (node (lf 10994736873683535806474) (lf 819741997224280094) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092016033906830) (lf 1044951123972915250) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 9445777891021384646692) (lf 8121147447) (lf 8121147447))) (node (node (lf 9597722763) (lf 819734300642738192) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 819754094670823476) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 765686707202113544) (lf 8120901717) (lf 8120901717)) (node (lf 70927023726655) (lf 9003056040948131495986) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 14026940553) (lf 810731499300290584) (lf 14026940553) (lf 14026940553)) (node (lf 138551351550132) (lf 139651667968076) (lf 138551351550132) (lf 138551351550132)) (node (lf 1925351) (lf 936825693676175372) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 999886538786652302) (lf 86867861291036) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874249) (lf 1062972117136277518) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 846758097833099284) (lf 16040943787) (lf 16040943787)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 819754099167117364) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810471) (lf 105563719991326) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724066449) (lf 140752454680632) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926621024313) (lf 9445579733737291612198) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 81000833945388945089052676) (lf 711647912404434960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772813337) (lf 139650057355316) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007691) (lf 8707709954294892953608) (lf 1007691) (lf 1007691)) (node (lf 70927023808609) (lf 1062957271447273528) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 117108257235091) (lf 810731499300421656) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200686117023) (lf 1144052852273938528) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693637) (lf 8707908114877520871436) (lf 7315693637) (lf 7315693637)) (lf 3277113)) (node (node (lf 6509797401) (lf 376860) (lf 6509797401) (lf 6509797401)) (node (lf 15772262603) (lf 950352990869733412) (lf 15772262603) (lf 15772262603)) (node (lf 138554371768524) (lf 9445795896623801139220) (lf 138554371768524) (lf 138554371768524)) (lf 3441021))) (node (node (node (lf 1006706695) (lf 1144021520621748288) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 138549069316126) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 1062972121565462608) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114816755) (lf 8707709972986590625834) (lf 17114816755) (lf 17114816755))) (node (node (lf 81604190059559036492267526) (lf 7084369458605781860368) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12819341467) (lf 9150485886046581620800) (lf 12819341467) (lf 12819341467)) (node (lf 9224371956932425629850) (lf 666609714423037964) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 9445615774628938547260) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 9150404799263056248856) (lf 12282159251) (lf 12282159251)) (node (lf 140750441922748) (lf 950373879711924232) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 6936777490517815869454) (lf 7449944167) (lf 7449944167)) (lf 3359055)) (node (node (lf 1351717) (lf 900825483422728220) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 1062972118612672548) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846332147) (lf 7010564478907416199204) (lf 16846332147) (lf 16846332147)) (lf 10939924496))) (node (node (node (lf 9740205143287027277828) (lf 1144050657881211000) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 31339638464533) (lf 864790088797028398) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777863) (lf 7674476113383164837896) (lf 1777863) (lf 1777863)) (node (lf 141304224719085) (lf 1062947375842525234) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9346855575561) (lf 112159850332176) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004373065121946) (lf 1135012667535917120) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1827023) (lf 9445480640251838119948) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 9003074065242245660740) (lf 3244301) (lf 3244301))) (node (node (lf 972861642219094152) (lf 1134990677303361560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7822338331541218279556) (lf 950362884863918092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016103) (lf 7674584206371291693076) (lf 16712016103) (lf 16712016103)) (lf 3162467)) (node (node (lf 127005875298439) (lf 1117009263874179100) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707854109071898083468) (lf 1004406082405629994) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905641320661) (lf 7010609514903689986084) (lf 136905641320661) (lf 136905641320661)) (lf 13086605340)))) (node (node (node (node (lf 1597575) (lf 107212987695134) (lf 1597575) (lf 1597575)) (node (lf 33538124898341) (lf 7822230222052832739358) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523155985) (lf 1099000916571226162) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130791) (lf 9445831934216913190948) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403045515) (lf 927820693310242832) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 9150449850652492824628) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 6936777487219280986120) (lf 6510288921) (lf 6510288921)) (node (lf 141304358887615) (lf 9003083062545895768114) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10403094675) (lf 918817891967795224) (lf 10403094675) (lf 10403094675)) (node (lf 35738356146207) (lf 139651802185806) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990891) (lf 1152998479011184652) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 8191210140077751713934) (lf 1144001175226662940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455598217) (lf 950352989795991572) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1062930883168108564) (lf 1941613) (lf 1941613)) (lf 3195253))) (node (node (node (lf 4630814725) (lf 100066497658934) (lf 4630814725) (lf 4630814725)) (node (lf 34637770711055) (lf 112160789856286) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912656949392) (lf 1062972120223285308) (lf 114912656949392) (lf 114912656949392)) (node (lf 136905641238745) (lf 8707664936990316838954) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 112709673787531) (lf 9371657637358869921808) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524279136281) (lf 105565330604086) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056413) (lf 7674728314962298044424) (lf 2056413) (lf 2056413)) (node (lf 70926889590849) (lf 1153051255569743928) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 810731505810817156) (lf 10200907800) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200551833759) (lf 9372081032898448162936) (lf 140200551833759) (lf 140200551833759)) (node (lf 6778560549) (lf 9445795892225754628108) (lf 6778560549) (lf 6778560549)) (lf 3277117)) (node (node (lf 4362280977) (lf 98962489376796) (lf 4362280977) (lf 4362280977)) (node (lf 8634004080183119200394) (lf 116009483042852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503584176538450182190) (lf 6936723459416915230756) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 112163273048140) (lf 10134560903) (lf 10134560903)) (node (lf 33538930286643) (lf 918833285130780716) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002018649834406084) (lf 1099005866588143720) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056427) (lf 8707718980185845383210) (lf 2056427) (lf 2056427))) (node (node (lf 113809185431691) (lf 7527136352371890192400) (lf 113809185431691) (lf 113809185431691)) (node (lf 16845873331) (lf 112163071557696) (lf 16845873331) (lf 16845873331)) (node (lf 6510321693) (lf 6272631652368769122316) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 9445669817824467091516) (lf 3285391) (lf 3285391))) (node (node (lf 6715326495144419672198) (lf 864774697781821464) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663171) (lf 1062972116733624328) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 7231970431693979353102) (lf 16577847527) (lf 16577847527)) (lf 3391829)) (node (node (lf 10773348927598900822020) (lf 12885426204) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960662733) (lf 1153044111160246308) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224480056519836713138) (lf 8781451909986754379812) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212584632344))) (node (node (node (lf 84122371432581) (lf 6641512492847125954576) (lf 84122371432581) (lf 84122371432581)) (node (lf 64325524299813) (lf 105559559241774) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023635) (lf 6272559592575707807752) (lf 2023635) (lf 2023635)) (node (lf 141304224522429) (lf 7231970451485188653106) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 44531361898505) (lf 9664462864) (lf 44531361898505) (lf 44531361898505)) (node (lf 35738221912093) (lf 139650862661696) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471084095537232) (lf 7010528436916257636364) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3293455) (lf 9445831958406169002064) (lf 3293455) (lf 3293455))) (node (node (lf 10671579275) (lf 9298275989428408090648) (lf 10671579275) (lf 10671579275)) (node (lf 5302198343) (lf 1062965519932293132) (lf 5302198343) (lf 5302198343)) (node (lf 16712016073) (lf 9445471637450629873684) (lf 16712016073) (lf 16712016073)) (lf 3178857)) (node (node (lf 1368201) (lf 138546787385372) (lf 1368201) (lf 1368201)) (node (lf 100948774286038799349235726) (lf 1044951123436044330) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028021) (lf 8707709969688055742500) (lf 139104933028021) (lf 139104933028021)) (lf 112163272884252))))) (node (node (node (node (node (lf 155655) (lf 13087014940) (lf 155655) (lf 155655)) (node (lf 1908873) (lf 1135043453861691420) (lf 1908873) (lf 1908873)) (node (lf 113813078204559) (lf 1153037514493132842) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618513108) (lf 9002866882067200196644) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13490069641) (lf 9150269686876188377104) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460787) (lf 116554675683374) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023623) (lf 6567779555349635563528) (lf 2023623) (lf 2023623)) (node (lf 9445872513900345131228) (lf 9445579740334361378866) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 79724190736521) (lf 138548129792016) (lf 79724190736521) (lf 79724190736521)) (node (lf 11658630518499183001628) (lf 113263120072776) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 942147) (lf 801717703244398604) (lf 942147) (lf 942147)) (lf 3178789)) (node (node (lf 4093878293) (lf 810734797835190300) (lf 4093878293) (lf 4093878293)) (node (lf 1646665) (lf 1153044109549633548) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 9002776801278559600660) (lf 7449960491) (lf 7449960491)) (lf 3342697))) (node (node (node (lf 1597587) (lf 1335340) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 7084369466302363254814) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 116012436029496) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783927) (lf 1062940778772758566) (lf 17114783927) (lf 17114783927))) (node (node (lf 1155085) (lf 1134986279256293392) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 954862083492184116) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 936823494652919816) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099197104318) (lf 1044938474622779448) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1220629) (lf 1134990677302804504) (lf 1220629) (lf 1220629)) (node (lf 69823216672799) (lf 139652204838996) (lf 69823216672799) (lf 69823216672799)) (node (lf 8929278100447367282850) (lf 8707709956493916209164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195187)) (node (node (lf 2080579601) (lf 138546786959388) (lf 2080579601) (lf 2080579601)) (node (lf 7969930299079227113608) (lf 1044951121959649300) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104127639757) (lf 9445579723841686962196) (lf 139104127639757) (lf 139104127639757)) (lf 3424633))) (node (node (node (lf 10000375941) (lf 954870336271843392) (lf 10000375941) (lf 10000375941)) (node (lf 1573008) (lf 9150539910550412492830) (lf 1573008) (lf 1573008)) (node (lf 1728659) (lf 1062972120357503038) (lf 1728659) (lf 1728659)) (node (lf 1153058410315186392) (lf 1062942977796014122) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 112159850864778) (lf 864770297587679248) (lf 112159850864778) (lf 112159850864778)) (node (lf 11511056563710617616408) (lf 7822320307239519846454) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826971) (lf 9445669789237164769288) (lf 1826971) (lf 1826971)) (node (lf 141304358969537) (lf 8781505966376422457404) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 954862087250813060) (lf 810731502253277208) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362575929) (lf 1004392885984198664) (lf 4362575929) (lf 4362575929)) (node (lf 16443613413) (lf 6567779558648170446862) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 319523) (lf 900819985864507420) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 1004407181514620964) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663206) (lf 7010528450110397169700) (lf 139654017663206) (lf 139654017663206)) (lf 878285499884830736))) (node (node (node (lf 7305658333200028598407) (lf 1335392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325524299827) (lf 1117004865827602476) (lf 64325524299827) (lf 64325524299827)) (node (lf 778329) (lf 1153051261139943532) (lf 778329) (lf 778329)) (node (lf 114852675792889672658419772) (lf 9445795908718429044778) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 113810124955783) (lf 9150449830861283524624) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819194011) (lf 954868680561950784) (lf 12819194011) (lf 12819194011)) (node (lf 14832804045) (lf 7674584201973245181964) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 8781713131959281877052) (lf 3211529) (lf 3211529))) (node (node (lf 3825410057) (lf 900803494800850968) (lf 3825410057) (lf 3825410057)) (node (lf 97926681115943859833552900) (lf 950349690724188172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 9445579720543152078862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359063)) (node (node (lf 1026919682161262724) (lf 954875276826345500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 1044951123167608870) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867061) (lf 882795691481956388) (lf 68727597867061) (lf 68727597867061)) (lf 107212585041944)))) (node (node (node (node (lf 1138821) (lf 138551552344092) (lf 1138821) (lf 1138821)) (node (lf 58827026571307) (lf 10603560990) (lf 58827026571307) (lf 58827026571307)) (node (lf 8191291231262545068174) (lf 950362887414054962) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298262528114529304756) (lf 9445669804630327558180) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1006739467) (lf 79167790219280) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 17046683694) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 9445471630853560107016) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 9002947954557074407474) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14026940559) (lf 9372080975723843518480) (lf 14026940559) (lf 14026940559)) (node (lf 16980123837) (lf 113263388508236) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 846753699786588172) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 87421577519247) (lf 918821190502694940) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729796874309) (lf 950362884998135822) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 8707664924895688933396) (lf 15906726059) (lf 15906726059)) (lf 3309933))) (node (node (node (lf 1409359877) (lf 13087014958) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723149) (lf 7527136360068471586846) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858317001) (lf 134154579509304) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926621122665) (lf 8560136018197622521894) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 42334217707533) (lf 6715326490739862650896) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107986125593821334) (lf 1135006070466150452) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778333) (lf 7231970428395444469768) (lf 778333) (lf 778333)) (node (lf 70927023841401) (lf 1153024867290284088) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 46732801187861) (lf 86871619387416) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114341567) (lf 17046683744) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 9445615748240659480588) (lf 7047258181) (lf 7047258181)) (lf 3522869)) (node (node (lf 6510092319) (lf 105557411610652) (lf 6510092319) (lf 6510092319)) (node (lf 8560262142083443753096) (lf 1153037513016737812) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307833233612) (lf 9445669795834234535956) (lf 130307833233612) (lf 130307833233612)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (node (lf 11289920813158069854242) (lf 1134993975838244894) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 102762974726248130400632852) (lf 1062965523690389572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599027) (lf 7231970447087142141994) (lf 16980599027) (lf 16980599027))) (node (node (lf 25840603766799) (lf 1143993478645399568) (lf 25840603766799) (lf 25840603766799)) (node (lf 11511308769138242387992) (lf 12214599734) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 2056395) (lf 6936615359831718608908) (lf 2056395) (lf 2056395)) (node (lf 141304291885248) (lf 8707746011679214305340) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 10268893319) (lf 7379517368183718068248) (lf 10268893319) (lf 10268893319)) (node (lf 12953575613) (lf 116007603994632) (lf 12953575613) (lf 12953575613)) (node (lf 16443547813) (lf 9445471634152094990350) (lf 16443547813) (lf 16443547813)) (lf 3293509)) (node (node (lf 1368227) (lf 1116992771199516700) (lf 1368227) (lf 1368227)) (node (lf 114912724082829) (lf 1044951123033391140) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983758) (lf 9445498667844487168036) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 878307490117713936))) (node (node (node (lf 9740205138888510980100) (lf 139651063988320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538930286629) (lf 16643981356) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038938879508502) (lf 1153055659991761012) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139105067245805) (lf 882803388063350834) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 927828394321764486) (lf 109960827043856) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 855787295240175770) (lf 9371900858127027437632) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 794719) (lf 9445471633052583362572) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 9445831947411052724284) (lf 3326217) (lf 3326217))) (node (node (lf 84122707067016) (lf 116558433779736) (lf 84122707067016) (lf 84122707067016)) (node (lf 125908377247941) (lf 1004396184787566604) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757368004680) (lf 738671706507608084) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473761)) (node (node (lf 10847144912192639614982) (lf 13825064988) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707800064226900869260) (lf 950357389318963242) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 112434676543674628493180980) (lf 1071946878650089508) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1144021517937393688)))) (node (node (node (node (lf 1138823) (lf 864780749256523806) (lf 1138823) (lf 1138823)) (node (lf 10994736874783047434250) (lf 864777994169073694) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 1062965522482430002) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 9003074047650059616292) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403029131) (lf 864770297587531792) (lf 10403029131) (lf 10403029131)) (node (lf 846776247694688404) (lf 9150404814656219037748) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5973385241) (lf 6936741458422261956616) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634747998) (lf 9445777898717966041138) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 936828446616682632) (lf 819738698689249304) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564735) (lf 954876377143345230) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1044912086343680012) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 999903581552459926) (lf 10603446300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128106595147973) (lf 1153044109683851278) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 855765297222058004) (lf 16846250155) (lf 16846250155)) (lf 3342703))) (node (node (node (lf 2483134469) (lf 878307492533633076) (lf 2483134469) (lf 2483134469)) (node (lf 34637770743823) (lf 9150449838557864919070) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912791199944) (lf 950367286131720252) (lf 114912791199944) (lf 114912791199944)) (node (lf 113643749955258445950812216) (lf 9445795906519405789222) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 81000834017446539126980612) (lf 86871082516496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279136309) (lf 7379562420672666271798) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827037) (lf 8781496930589865377800) (lf 1827037) (lf 1827037)) (node (lf 70927023808577) (lf 1098986069003108408) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99516071190661) (lf 819738698689380376) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819292319) (lf 138555109113976) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 9003056020057410568204) (lf 7315693605) (lf 7315693605)) (lf 3326265)) (node (node (lf 4362313745) (lf 819754091852234780) (lf 4362313745) (lf 4362313745)) (node (lf 13758980235) (lf 1004396186398179364) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9445831925420820168724) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 2617319431) (lf 954873085252239432) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 139648580960286) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 1153044114113036368) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816747) (lf 8781496949281563050026) (lf 17114816747) (lf 17114816747))) (node (node (lf 81605370651179753903570950) (lf 819734303461523472) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16845889725) (lf 9298059838636526469184) (lf 16845889725) (lf 16845889725)) (node (lf 6510321749) (lf 6936642381429482881036) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 8560226102284798001212) (lf 3195139) (lf 3195139))) (node (node (lf 10671546503) (lf 9297978751853001097240) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 1004417075240370184) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 9002812826777043746830) (lf 7047274535) (lf 7047274535)) (lf 3457359)) (node (node (lf 10773132750418740527108) (lf 918839882200645660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121510062301381) (lf 1098994318561935396) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443662515) (lf 7231925407792333471780) (lf 16443662515) (lf 16443662515)) (lf 13087408144))) (node (node (node (lf 84122371432583) (lf 1144052856904466556) (lf 84122371432583) (lf 84122371432583)) (node (lf 64325255864357) (lf 98962489376814) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023641) (lf 9445363544462503018504) (lf 2023641) (lf 2023641)) (node (lf 141304224719037) (lf 1098976173398360114) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1140973581) (lf 927820694518611984) (lf 1140973581) (lf 1140973581)) (node (lf 1126003272882405530) (lf 1144019866924875840) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2089183) (lf 6567806579146423091212) (lf 2089183) (lf 2089183)) (node (lf 3293453) (lf 9445795923012080205892) (lf 3293453) (lf 3293453))) (node (node (lf 118757524684936) (lf 1143997876692320280) (lf 118757524684936) (lf 118757524684936)) (node (lf 8412634141899923931268) (lf 950367282910494732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 8707601874500905631764) (lf 15638257865) (lf 15638257865)) (lf 3195235)) (node (node (lf 1035927981061849222) (lf 1135023662652096540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 950363986388828202) (lf 1695823) (lf 1695823)) (node (lf 139104664576213) (lf 7231970443788607258660) (lf 139104664576213) (lf 139104664576213)) (lf 98966985670684)))) (node (node (node (node (lf 1204363) (lf 13087522846) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 810734800788160542) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 1153037515030003762) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 765703199876530214) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476787339) (lf 954842291477118992) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930803) (lf 9371810779537410097204) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973286937) (lf 7674647250169005228040) (lf 5973286937) (lf 5973286937)) (node (lf 140204578824383) (lf 9445831941913494585394) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12013707411) (lf 954846689523630104) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956079) (lf 14227865684) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925315) (lf 7010609501709550452748) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 2080612377) (lf 3087368220) (lf 2080612377) (lf 2080612377)) (node (lf 128107668906181) (lf 116008409301012) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 1098959680723943444) (lf 68726792233005) (lf 68726792233005)) (lf 3277173))) (node (node (node (lf 9463472261) (lf 107214598307894) (lf 9463472261) (lf 9463472261)) (node (lf 61027123585063) (lf 927828391100006430) (lf 61027123585063) (lf 61027123585063)) (node (lf 696403) (lf 1071979319478042684) (lf 696403) (lf 696403)) (node (lf 9445854497302812360920) (lf 9002812842170206535722) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 112709673787525) (lf 79171280011280) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737953542169) (lf 9150449851752004452406) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 8560226073697495678984) (lf 1810587) (lf 1810587)) (node (lf 70926889394241) (lf 1153055653616320568) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 954846693886673028) (lf 1134990677302935576) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287656606) (lf 950336496316022792) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906709733) (lf 9445804899425009385484) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 6509764625) (lf 12080021532) (lf 6509764625) (lf 6509764625)) (node (lf 1679437) (lf 122606552809508) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 9445480653445977653284) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441023))) (node (node (node (lf 10134610055) (lf 13691805772) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579237) (lf 98962489376812) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 1153049062116687976) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072701) (lf 9445615764733333897258) (lf 2072701) (lf 2072701))) (node (node (lf 87420906365063) (lf 7600923328666862616592) (lf 87420906365063) (lf 87420906365063)) (node (lf 12684976283) (lf 9150503900445091135552) (lf 12684976283) (lf 12684976283)) (node (lf 6241820749) (lf 6567779557548658819084) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 8707908141265799938108) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 1071972718918615048) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 7674692289463813898254) (lf 16040911047) (lf 16040911047)) (lf 3424597)) (node (node (lf 88255274414894044026257412) (lf 1116998268757737500) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 121510062301325) (lf 950352991003951142) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007157) (lf 9002812838871671652388) (lf 2007157) (lf 2007157)) (lf 878301993096364056))) (node (node (node (lf 10268778629) (lf 7084234350616960499728) (lf 10268778629) (lf 10268778629)) (node (lf 64325524299797) (lf 12885426222) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728663) (lf 6936642379230459625480) (lf 1728663) (lf 1728663)) (node (lf 139104664527069) (lf 7674692309255023198258) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1140957193) (lf 1116971880478933008) (lf 1140957193) (lf 1140957193)) (node (lf 68723839311917) (lf 9298276011418640646208) (lf 68723839311917) (lf 68723839311917)) (node (lf 843877) (lf 7674611223571009454092) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 9003074085033454960744) (lf 3195157) (lf 3195157))) (node (node (lf 1302683) (lf 9372062965723380514840) (lf 1302683) (lf 1302683)) (node (lf 13893181639) (lf 1062972117002059788) (lf 13893181639) (lf 13893181639)) (node (lf 1117020816129425608) (lf 6936723450620822208532) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211625)) (node (node (lf 1908903) (lf 139646433230876) (lf 1908903) (lf 1908903)) (node (lf 100949364644900102929465358) (lf 1062965521945559082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641205973) (lf 8781496945983028166692) (lf 136905641205973) (lf 136905641205973)) (lf 113262784528412))))))
set_option maxRecDepth 524288 in
private def p26072 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1c108871f0e710b2e0048cc51926071c1fa8c81194e0b2c66083491962141464c82250a0e00ac024805118ea32f41f7818b012214d41e38a5d1e8a02e464f86f102320a8436a87250499141e0048cc505960d246588cc10a0a326411285850a9e324c0e383f51902329c0e681e70516327c08c82a1049a1ca436d87231e820852282c009198a0b2c1a48cb10a9e324c0e383f51902329c0e6850503ce08141458cbf193e046415085a5011a027c04c8c7b18ea016401a83af0e2a1b6436b87270016141c12845a59902327c08c8557038e2d545ab821b0a3e16642ca82e71986093439386d90e2a07ac1d7824100a631ec01481250912064c20680f08a0b3304024805118ea32f41f783c7045e29921a4ccc10a9e073414881e70092014463a8cbd07de0f1c52e822705a63262165c009198a0b2c65882910d020d3c18a42cb801233142a78c93038e0fd46408ca7039a2d545ab82cb0bda32641118c750092079c102828b197e327c2ab81190542093439386d90e2a3ccc1a48c7b068214121a4c009198a07342a7822318ea01240f3828b193e324c0e38ca705420fd46408119049a1c9c36c8715040a32fc2ab83490c6a331c1a885051e6d0d260048cc50a9e324c0e383f51902329c0e6822318ea01240f3828b193e0464150824d05921c943d6873085970bec6498009198a0b2c1a4854f039a2d545ab85a5193217b62c785ad043619fc33782e71e5116960048cc519260fd465385a51e1e05bc49a828b193e0a8419589368b4b324c1fa850518f608cc52d42cb8a9e071c1fa83510cea16b42c085890b1e330c64c8559046a141463d809304261c8436c87151e65002664982cb0012081465f40098df6327c65382a319760b4465881c707ea155c004865f0cca198c6608cc70a960d442d685810b12163c6618c99046a141463d80931e661c5436c8721042d14166538247021231d4787816f04460d1c49c4009994e18cc2968557001215aa185c35900a215441bb428586b201442a883788013329c319852d054632ec37d8c9f07ea32040e6877f0db21bcc37f873b0f161e742f885ed0892112c2828cbd06b201442a8837b03ce0efc1428cb1001233042d2822505c63262004ccb1077e0f9c63a818b061632c40c58035194e0d0415c8131001202d44d5c0f3048d0b2e64983f5040a32fc2ab8ca70c6614b416587350dba1e0c2b542cb8596329a38fc7ad0e3d1e6e2c785ae8df7329c15081c70ba60fd4640811904a21c9436a8731040a32fc31982cb9e1e0b2a1facca7039a01341fa8cc10a96079c0fc820504b60a2414a8c93197e327c66281c70aae0a8429685d30df6197c2d685890b1e330c64c823503d6093c299c7150f5e1c9a1fac53307e91bee2e981cb0f36329a1fac3f518ea013465381cd03ce143c29485450a9e07e465f8cc51926298464c86fb04c6327c08f8f09028a04f40a884a702ed1bee2ab8cc50c663d2406080f3048a042463d80930466016479989ab14ea1c5c0d186db0df603527a4c557012a31ec7a3cf3315471c4c36a877d0ad529860e68f0b07ea31d404c821a87eb167402681cd014e298464c853303ce0fd479d85450aa2153c0fc822f197a0fbc65883c705b233146538cbf0c662a8c6498c9f05423d1c5494533994e096c1478289052a32c464f8cc50cca072c2e985330f3707e41028c93197e0a8431985ed0f361b543898725075e001c1284f478c3e0abc23c864494cf005c10d4a618122089c1fa8f47051e32c21fac0a70b3a013465381cd03ce143c2a285510a9e07e465f8cbd198a0f1c3198a6119620fbc52e8a6704c6327c784861f05a2191423c82b087df0fd425d83ee94c31674332827314c2297427583f48def1da437b4f4784b616140e48289052a329c64f8cc50a6619942e982150e3e1c8c36a86db0e721e6c39483090bda0aec1274f4580720d5c144828b190233140c5844b01720d9c7a1c6f50e971e843a54f41812631ec0488c750212023479fc04901813cf63c6870b8f421c2a79dcf3d1902329c13882611e753cf602681e70a9e329c662827304c63cee6588f3985b2327a79bcf3318f516d663d8cc3013e165410d45b18b6214342da4f358ce616b2799c1c900b208cc0f640ef8a921a1a076c0ed002e03ba798ca53120a034458d44219e62108447a841911f13cc64778b05083a2c1a1a4ccb1198e0d246534421884e10845874f2d8c5e3cb2797c0570aae07b2796c661166d3cae1ca8b0a9e53029426a4f278bae15043034f2588e611c404e80a109a93c5627a8f14873f02640604397873e0e5c2464f238b2a17222cbc59704353c862c885c49e3f197432d85269e3b05f401443af8aae07ba1d4c3af08ea0ea22c9c35908b615341bd45918b26164426a4f1b895605d278cc4ab02ed3c5e3b685738f661d722b8c57309fe15c21e4c3b1079110be27a837f076610bc2074f1586fe104a2e6c6590d4d172e2e685150b950bc6256817682f3166426a416f82f211e40b742ef85e2134c1774f138aaa161c2df4f1182a605ec0ce4a9d8a8215fa54bc5a70b52149a4aac17f032d12be243847701120eaa233c43f08ce12bc227494b92962a5c55f82b51539252e4b089550566252a54bc2bf05722a5a787cc8102c6329a786c09701361352785c5210a1a01340f34f09823e0962783c1c503b5) (q (ReplayFast.packedGroup 6 0xa2c1a1459783a2165a2e6c4f70b99079e0e681e686e70d641b9437986b20de22eec4450bb90496223812483ef073c0fb44658882119222fc44108bd118e2208462877b0d741de437586b20dd21bbc35906ed103e27a840e8437074410d441189ea1042206c4f50819104e27a8412882b13d420a46ab89ee1aaa351c4f70d451a9e27b86a684b3074c12c4f0983a63c227d2c15105e1066e27c819a832b13e40ca419789f2065a352c4f70d491aa627b86a89efb0cdc7be4f878c9a3e1a7b6c3331ed93d563108f549e2313e47884fa3829605c20cec4f903393e861d983f09f3f330c014419989f206623b3c7670c6d3e7621a83a6997b189465e4f9b891605ca7ccc2790502378a7cbc17302ee04d47b84cc389f2330a3dbc085029a3c623b1c7630f6d3dce25085e51eee3dcc31c40db81b6037c0144f77894213947bb4a0d89120eb2328c6510c9e149a3ddc1a314191ee63dd84f30f721a627cac61f0c8d3e4e2fe864088c3129c2304a7589f20cf453a4f91817e00a27adc4a51eb52d5e36186df8c36190a302c4f70d862d5a005c00b0ed21b7a230c60508c11dce27b8b568ec71dcc3b147558f761d527a0c65306223d027c7c03f018108460e882109eb711047ad4f8d887e125409785e909c6113a1b4c44106d13e2e23c848b0c853e2627586869f0f13dc361861b0d49198e22084e90c0a198a64cc33b09ee3262506c1bb14193d6e2fd8f5a9f0b13e464c495589f22552230c44109d211827c0c14d09f206540bb817301b63e027c1c4eb0d193e060998f708417082c17b4f7f9ee618da7bbc43f02563dda7bec4f902b205fc0ce42ab87661352154c2a909160aaa7b6c6271ed93dee0a884a702e53db627b86c51ed93de621f8f778bca113a5abc33916ad3dd620280ec9ee715cc3d24f7180fa01dc0144cc789f2331a3b3cf370f4511be3dd876708dd3dbe31086250a4d1d0e3a287428eaf1e643ab4f6d8c9a1a927b5c60509d21a2a7b4c49509ca10fc2f28669030e113a7b3c14d1eb93d9627c833b12a9118609d84609ec7111426a4f619e1a00a27aec4f91eb93d7e241848b1ebb0cb44aa4f5b89d211827acc61d0c32149a3a0c7410f71195632b86550a4d3d5e023813d003e03227aac4450caa17727a9c4f70cb20cec3554f518882139c230445d888211821b4c36908b93d3e21883b307d93d3629f85ac9e97110422e47718ee61dc27a4c58914c102b606380ad1a553d162a0860e9e83094c1794f3b895a05ca79cc4f9066205640cb4cbb895a32ea661c17d01b606523aeccc30eb93cde3dd87b89e53094c1564f0f89e6185c18d86988f670dfc1d647b18f661ec265fc4ad197d1d7e3d4875e998f0cdc0ac8954998b1ec4661c7b30f79330632c861b09ee1b1c19786a4997f05340b94cbd8ab61a8a65dc15102e5329e2f985f90a4d1d063dd8740993f192c3344c99829a2552649c4a50c85076e01e81da990301bc389c7130f5a1b9263dc5950b8d2d5e32c8a758c4e1a92533c047019129960238f0d0181298629f85ae94bb03dc05a4a5b821203020f5c2a30ab207aa4cfc5610b8d032e2a3868a818f031c00780ca9273057c1674937895a05d249ac5610b2a299c0fb479f8a9a18223cec66506111cf63ca873c8f2306e448c47818ab6171a399c7090f5e1cca3bdc0930466084a3a7c4a90afa19120f5c1c5047e07aa39dc09f04351a4602380c90d220c521e9c4d51e1a0f4c06447398e3e1c1a398c7690e9d1cae28287068e530624059472787aa0fa426a47258d020c52391c987122a06a44de4721823e1c5e023813c8e0b024405c46ff88ae0512324c04f08b605122c9c04f0b25190632084770c911bee3d087808de716242d646e38306060401446e18f5e1bca36ec4eb0d151b6e28e85c68db3018410d851503ed093e0e382a1049d1b5e36b800a8dab064c07446918d0a19cc786437b86b20f9c1bd4689839a013414781e68cc7128c230462987c60f4426a45f18f5a1c922f7c6e30e0917b634484bd0d210c1e0c483068b6b0d641bd45a58bde1d343ca879e8a0f1b843c845058f5a1c4a1fac6db0e2d0ebe28486e10ef50d262c5858d09a907d6293802903ea149c014862902b60ac21a1c1cd0a9e175c0f3801104b1085e33b863b0c1100260e68ca707ea3204004825b04c23cec1388279193e32646588cc503f208142eb81c90a9e324c65f81e70aae0044024825918ea0b4414e8cbb068607ac10b82cb8e2a1ebc390400983f20022108c58f043500261fa8c81194e073464981c7001233142a782cb19760a8c1088cb10522079c1028049197e31d42ab834303d61c5436c87210e4e085c64c8f390232093210bc091042e16042c28cc10d0216b21a1c2310a0a3262108cc930596084464c83f519020d0c63a818b0a0e324c65382cb19760a8c0048cc50a9e071c1fa8c81039a003c04f81e718f608141458059197e327c1d78119069114ce36e872a8a0f073465d85050436163c660822f133d141611f823d0b690d0e6498ca7059632ec1518009198a153c0e383f519020734024809903ce08141458cbf193e155c08c824d0e4e1b6438a81eb047e086c2ca8cc28423329c1658cbb0686324c1518009198a153c0e383f519020734118821118ea01240f38205051632fc64f8557023207ac1a4c533049908460c580910446) (ReplayFast.packedGroup 6 0x3f321d0c3a10a8601141bc506f8a7e151c31f44998932107c277506d823a027401444698f821f0c3ab877107f611a4277407d894e01f409c8170849f174c127506b808a150c1d08376a0d3163c833c54b0b5d419602480c8a03b4074830d0610352418e0d28922a0c3265c0da892ea03b292c498c9f9033e25c2492c925149a40744fd4925924a26640da8930a0bf13a427585b4a0bb37540c68d46a0b715242a685eca0b316548065057919626d40dc8a88874b121c23b8433074936ee6dd8df9043e348a6ddc223043a339a680ce5119fe08a46e44ce39a0236ec67d822119c536ee1138dba9a03349c6fe821f1ca933ae67582230452372a675cd01043a33aa82ac2271db1414e0848113081d168629585a0a0a3343c31a8d2a850717a4141504f8d8a3a5e18783549b7708b46e2472f80260302301cdbb1c4e40d467840ef89d2180c0778f4a85073e3409787650e5e0a0a74ac26b1b6d38f603f8079005124960d281a91249342e0d289cc99ef33dc71e8221043e342a71ecddb044e337a67bce3d1b8208b467b4d91803e05126c5c1b9118135b66c58d911bbe09e46b64d9184ee09d46c84d8b9cee362c1408dd09ce739cc73c8e9f0c663a5a739d04f1d2a18c4739504f8c6a18bc73b504d808e05127f6c5611fd9412e0dc8914a093136427740c3809602540615047809a014422f50458a32147c2e4504383ee18942b086aaa083151c304503f9e961174027813ca07b12f425f82f4a07716341de5039808e012c22f40dba046036a81bc6510d193c76801857e81b7036c0abd023033606640ab8f1ca06b012480b5033812a03aa818c56d205f1da4388502d82fe0662815c47909120eaa814c38501c2103a813c1ad10f1409628e860ca033012480c502382f6054c0cb4da98b9e0c942dc8da892ff1ac44bf44df89be0d8a810c9fd0d5e27fa80fc1531eb940760cf8972a03715b40378fb58dda1e127b9c6591ebe1a926a2c17b09a92a9e202843893a70ec41ff4933836a23ea3d5c6b512651e9619386af1de51e8e0ab8fb48eb704bc6a2818d1b551c0e30a861313a518e630a8f7288df14742d744678e161bd2228c5e70bca2a9a0aec11b02b910fe026838d8a9e079a0d3c97714a2069c4814389887e0e243ad87650ae611bc2f787a502d20e3431c438b809e16d21c4c43f08ce11441c581690e0617bc23787ab07110e2e1c5839308de1e8c31c449789ae113a249c491092e124c4b35019a02e1a342f6864f0a9e18320a3c14709dd405e2a581e6a02b135c7bf4c9fa02e40523b1c763193d1d9e325876709e5405e80b8931035a25ca80bc1bf034e293280ac887117206a447f501385e6165c177501192ea069c52747b98112054478c41478f721daa0a0c1470022050212bc25704a6183a045c00f0115403e04f80288db3027c36c4fc384a60bbc7e182f2a01b026410d500b86ba13521c4c3890c7140262ad8654a00f122c0ce4f2988f211dc1958f289e8305fc7a050058092079a801c5770af6149a3a9c5890a4d170e2be864689bf1d44388444d8b861704293417d8a920dda072c17d01ca06521e4c4df07921d4c22650018a2e18227ffc3b707e517562ea86089ffb02540604637856e18da7fdc6590d553fe60a881769fef330c3ca4ff58a9a0de27f9c37d0f5d3fc607080289fdf0de42a483f09fdb01840fb4feb810605ba7f4c6c30c9a3f9e30d86a29fcb020c0bb4fe384ae17727d8c6171f613c9e2bc8526853715442da4297852e3c9c14d4fe1891605da3b7c7570edd3f7e0a681769fbb0dfc21c4fdb867a065a7bfcf7f089d3f6602583769faf01a41d54fd580b6022a7e9c33b1f9d3f4600c813c9f9f19643524fcd8ca213527e5c3ab1f93121c3234fc7808e03027e2c4b50d2d0db6040836d074d3f0e32e873a9f83007c09e4fbf8b2a086a7dec59108120ef27ddc6510d151d862a385ac82b70ed426a415582b605523a9c7530ec13ee60b08ca89e2f135c2f48f169f6f04740ca4fb582a600a27d9c6131f63192c2794faf82fe0652308c3b30819182e308850f0c153c5e2778f17089d3eb62b081f69f5716442e447798c9a1a9a005c00b0ef13e662a183769f2f01442a881e69e6b193435249358c9a1a8a3d7c3b107f51eb612982a88f53013c1bb47a78766103a3d0c3cd09a91e662be83a886df0dbc7a5479786fe0e9a0aac15500511e562538f968f2716242d7477b84fe3e620edc53d03b51b660e886d88e8b071c3bd469983a224d227ec58b1e6909460e58250849b072c12641ed838e07b2109c1c9042508560e4821486c70d5c1b1436586ae0d921b3c35706cd114621f845083b307140ec41df838a077a1fec4f107f9113e21f844e889b10fc22644ef89de13f2279c4f30d311a5e2798696880313c420043fb89e20fea1ffc4f107fd07760e281dc83af07140eb472f8e8a1cba374c7a10dd11dde3d787768daf1ebc36b47498f5e1d22384c7af0e111e2e3d7878a8ea71e643a947878f521e9a39fc73f0f2d1da639f87868ea31cfc3a846fd8ed21bf2376c7690dd91cd63ca87348e031e5438045098f5a14223bac7ad0f251be63d686f88a131dd428447798ef214223bbc7770a113ea62ab81ef838e07ba10bc541042d0da625184e706d13e9e0a681968d3713cc34d4cbd89ee32f27cac4ad1f291cee0e8873a8687))) (q (ReplayFast.packedGroup 6 0xd844e4473f88ee3f82099c73f0e390496099812485df074c0e882eea2ef2b9c0d289d8a05340a43715169834a275a832d1691286419448c50dd928643728bacfa3005145ce8b7894322e30694578516f928627728b6c5490a8e3d2a8b5c047027d45a60d4819f1286276a3d3c4310f4d3de628a85ac8ebb3ecc3ae8f78a2cf016c014516580620772092c18102493fbe7f783eca2c701fc8b0c13702dd077e29881dea2bf12240bb515d80c203a27f9c4191fe53de62708f78a2b711ec26a5159894e42ea3cfc45f0f3e11724a1c1af034627e2162c2bb05820b144a1495785760b144ab43398c4e0ce47fd51578a920dca8aacf7102dd2c860448f1a88a3096c22885e91641454e1fa86f4964b142c2e44aa9964a2aa45594a9185860af454851518dc21b9a8a7c6270d45453629f857ea2972edc02b8c808cd317943344087810e0eb2800c50b20014526756827b1be1182628885230c112c9655485e916490e0e0fb83830ac21052315c5190a4618ac85651098a320d6c28f835d22113dfe24a8f7ea28f016c074514597ba2ec41348c208537014414d5143809a405a7dcc09501d111be287846e9907320c7dc468d8d8a1a327ccc39b1f31450608f82f29ef312547bc513f8806135289ec50d0a3a1822641c16302ce320a89dc54d009616d289cc25f1b1d44de23984d4a24b175c89251358a8e152423245ab8a1e14742d54fb99f723672899cda102c232aa824c3b1083616e4234869a9fe3106c82440c58132031206ec0dd1fe1199e1818666a2630e1420a468d8c9a1a32897c32f0b9944b61978354a2570cbc7e74fdd87563f741d451298a920e2a893c37f21d518de30a8636a24b153c3045123882210541bf843c955317942f38aa8a04b14348125121884a23ba88fcf091b36143c28e85af0d1d4476006800f01d142b61ad844309193e8e25381351f4509560d590ac824b0954092511b88e211fc0b841258296049288cc47108fe05ca7cdc4771f3543a60a7806698cb074c0e782ae90070544632817690030eb41d385430b6904ee4008803005101d609d8fea80e701cc0008074a17705447f250858c4e188412c48a1837a07044504fbd89763ef278bc49b1e2d41960d190ba86430ca4190424f84c6093a0a9c15303293dce13c90849e4f0cec7b9436d89460db2153c4d721d105762a68f2680c7018c153405d80ba05727edc09920c93d060ac8fda89e70cdc7a041db838a076a21fc5d90a3a145c2e485db0d550fee14a843e83e3184c27941e384a6078c0f081f086fb107c1be83faa22f13547dec0a11f7944560bf84f90ca613ac26a5113829a05dc6618f70a223105421b4ee98bfa17b260ccc191dd209cc13e8dec9dd33aa477482771bf9319623b82ae98333aec70b826f1dd12f5660c8bd504d63192887c48309a943de21a90f682d705ac246510d9ada367c12f8d7aa21712140bb51098b8e1052883c4d30d1944168158f18a20721a46ddc1a5101534066dd8d00a20306943e450ff8362201a87ec1d519c608ac67550fb85ce135287cc6530d1943de1ac835b010a12ac1d34875a1ee1b0435c8874a1ef214435a8854a1eb069440650f3894a117a3f0c7e1036a1fea878c159056143be25485c2a1db081432041f3865e413a0f8c2a903e207cc3718f1f05e543ae06e83bb081d43a624884ee9e4f116c1bc466b8aea3c9a333c667096619aa873c09f1f7d439600b80c0a1c7003400b80c486f7012c2a4837aa1c32bc486fca3521bb06944ee50db862e0bd286cc4f509f2435e006800f01e1435627d8920a16f42dc547502790f606e44884931926206940d49026a1a707dc10450d196562cdc3588b389e5f147410d4c01813208425facc0117ea088461e4c01843a08ac6004bb7838e3cba5bfc48508e605c25b7cbb716de08845bf4bb7843e08b46004b6996d22edc1138bd4a19f302410f8b86a19b06cc0dd892ca19708b4634502f8ad640bc0ee50c98e1e1bb403550c78dda1c3a862c5150b5d430e59d86b9165943061fc88f8a17f06b44ed492b925628ca40cc819034a1fea85ec9db13be1ad44f050bb833e06944ae492b836a24aa85cc585042529f653e81a5142d42de54486b5151542d685a8a8e943306b450c50b58d622a2253cc5830b450c86190832714f13c4e1fc8f12a16703d402a806aa1631cac84e50af837606dc45a50ad932a070c44641ab8356068c0d788a0a157119c05950a9946e069457950a780ae424a852c4f509f2043407650a3837228ca850c05703dd2cd636086bd1669427e2aa856ca13b01641209092a13713d427b85caa1332bf457d86b115e1425e2ad84f509ee16242e2509582ce01aa849c55903d942460fe82b0a11f1ad4596508d8ada422e3b4871ca11300dc0eb5087895a191a842c27104ea38020aec16b02b9420e01c83631e8602d2840c0311e0d01960328061081d41fe2c7873a9e7b3cf42d150318aaa14c4818907aa0fb16242b084050b9141ee01b8f06a0f301bc738c7510ddd0ff61be841f07f90a9e24586a30d4a158415381f69b37175c12c4d759aea366c6f482691ce141d683a8b05083e2c3a6c6c9a7036a24fa6bacd751b1a09d46ec4d7584be09846ba5077a0ee09d41308ddaa0ef37b41348e74a0eb106c2128b06a0e716242d55071894a13a42fd8f4a9f671abc7d94fcd89d6) (q (ReplayFast.packedGroup 6 0xf0c08088ec9f9719ec2d84fc58ade3ed40384f379126179c4534acfa31215c2148c291071928a604182f0939b12a47e545c38952187c2e144b58362251a259c627056112c68e382a687fb185c1be41f18d6a126c20f84b107fa1d543ab876b0f8213bc25981f08963126c30984b50962051a3b3c61306f912662f286130ecd0df624c85b90ed61d5479b8fc506f9254e5148953159e273290bc61b1f9d2b3e0da8acea42b05fc26a52138afa47fa908c4e909a9483e275915a9a1712b40bd4abd808605ba0b9c14d1f6e05ca514ca291a163d9c55e4d0b939a06ec5674a29959e342c514520d810605d2905c6b9063e4122904c4a90c8d481e1a88e5aa40b052c79d52038e7e46ba900c4d1097e10d41b580bf07d947fe25483aca3fb10142e551fb83a6073c15451318a5e44c28fcc17f0cb20cec17a4005800a000c8ecc0ff21291ca607f87288e8b15642c3823523b11406282871f1e6614043a251f79ca638bc1198d6095472a8c0f651f586763e1a8f9ceed1cb608d471a4f7f8bd23dfa486c90d0d6223fa8d1c61f095a3e543218541234547c68bf8f090bb613528f7c0891e3147b657c86bb15f547ae21c83690875296612f8e98948f006c01080ea943b291c50e4a49840e05ba512c14d0329288e5238a22943b28745124a47949229642f58a469493179c2f48a48a3d31d44377806c9e873d0c05c51e78726420a50ec5e5143946662858f78964714ec8b24aa995522cdc55885eb16454526246859123313d860a58f60a27f064489f5113821206527dbc14d02ee444c0868fb69dc7031c2758f0c9b3f367c31a86311dc5367e77786331dc91dee6cf877b2291479613e8dd084cf099c1324e6d9cda098c13b8dd29cdb378c1358e6ca3c70ccc8f0c6271f9d477e25685c2926700bc296839308960d948c4856e8e5700c4850872b1e0d23ee29b822d20f523863aa8f370f5e11b434b48b38c3e0ab244fc32b061a0d52440c8fb11c2227c4408f671165227e499889e9d670d3c1a98eb29e8329d42698f40a37f056c29351a9a37e46a247dc8fb0376227a459c8b311f6069444f51c787fe1daa03dc14f00f63c6285fceeb1c06088472d50b19ede24d2857c53f0c811aa630d86a888bb44d4232845d07ce128c7ec50a38a860de2808c3c107220d8a216c3f908592c765708b190d722c72675c6bf14d5338e8e291c6842b161410a4a51a162077219fcfaf067d09560608097032906ae12a81ab14a242fc44b4a5183420694471425584aa42bc85188b084ab09544c54987912626f40d689869303293452786af14a125de4bb89750d5e25ca487c6bb0d6a26020d3c1a70f571eac35a86bb121d1eae48186af1201069e3d581a70d5e40423d5c1ad037e1eaa66ecce319d608bc1128cdca3bb044401f839e807714ec140803b03b9431e01990c700dd476e29881dc84a30a8412851d983da0014109419d89a606728ebc335209d016e02d9032a3ab053c06f819490ff21fc44181b712b921fe0dc81bb10fd473e8e7827504d239e28e7cda104be364a098c11902613f768e78fdd0879474e65c83931da947461468f08a39f12a421e51cd877210528e5c019003e03aa8e4c39511dd471e57c8b2b0d722ce28e2d1c515fa1ad457851c58d6e1b045974a0b8d761ad450550c7a18e076a8e1c6bb1405140e19d817f1f9e173424590e70339094628285f12142140c1284e718a5e0e4c0398e7106c5470635d86af165d46fe0cb906d82ee05cc02d804120d9180e7128e1f044a08741118602a37b111c2208144a377317c614863118b946e602a802d01ea01ba8dbc52b0aae0e542b650078a5e2edc756c3631d0b1d2438a4e77801e03aa700d117200d09961328ddf1d0a09bc73b426584ca380412f8eac84cb09741328df0a34f108c8d351b5a206207a1ffc7551e6e0ffa8d9c33106a946c62068411070a03a28d7c4ad0c8535be6b7826d1be10b161a082c5129536de6db8ebf04ea38728d6c11d027946ae22084450c1d1aae0a68fae8803189c35543ff88020ffc2368fc4a35305340cd46d78cb21a8a054c3570e2a1c6c3a486d70dda0d8c054806ea32700b429583c722630e4c1b14fe381e6464c5784d9f9b2a367c13e8d6e9f03081c39f417b9f0205ec8894fbd8b32086a59ec1fd02ed17fe89886bf16790dbe2ff84a506dd22860d988a08c4713447de44978922125a24fc6231fc5054e0bd81528713127c1c441e3839a078a80ac4952029469e2158b068b370ed42cd51a58516468e2eb860e9f9311d47e451a191ca1ae44844b3d95fe1ae459e519f8c3a191a8cec04d03cd466e2a3860ea2ff111c2228258a2632c043588afe956b2ad43588ab292f725ec35889789ea30ecc8984a91a2fe2b4a4a6c4a51ea125165488945056e2532893c433224d402e221900aa327464c56951998abe17228cbc3f307de0ecc21d51959b9e38641138ceea32710ac4725191888a18328c7c3b3082118de2f48636a2b70ecc8ad8414855713d4155437186e2117a8c6c3e107aa10328c5c42f0afd46263a4877e9ec7149c78f8f62a30f06943fc4f6188fe053c7b05185809e0e9a824c4d9209145a64a19168a307004c012813ca3033c34064517f883e2b828bec5490b6945ee018853703b945e608f804d0289447e65e914d153a1a1a0aec04f02b93f8608f911e9393) (ReplayFast.packedGroup 6 0x12c41ff845e89630c34146901288db0c341ac851f00463d2c1ffc21b20790ec61ac8015004e04f430484628277207c0de84f90c5a0ffc09d846d07621f82236c13b07fe13e40de862d10c60ec60a684a7198e18aa0cec4e90ffd04ee1ff83b1037a18b43f180150a3e148c01380230a32144400e819d0d9a181c23684b10376203c09d85e50fea16e42e78f0489b316e418f869a89631f8c0de83b107fe067423685230c5a144430386cd0a3e146442388530bca173c41585b91e0906761ff83b1037a126c3f1835d088644540ce88430ff6211c42a8ff10c261db42b98f8d106e13cc41d89a7105506761ae8443222a0ffc805819d037a184c3f1920b093b06ec3fa446da01621521ffc1bd0c5a0ffc7b2848b0da63f4a1ffc35d088644541ff819d10850ffe19d902d07621f8c0de849b1fe21dac3aa841b019a274c2db83ff1ea50ec60de862d0d5a0ec443a846b9fa60ffe2458f64876306f435a86bb0d5a0ec4508887687631ab479341bd8762207423583ff08da43f40db81bc88db43f43e381b30f9111ae1d8884b07fe0ec47b387e721fe1f4a234d11510b90ffe1d883ff048a212a1ffc7eb0762201c0d98a290fcd0ec63f584690762208443943b18fd61394234885f0fc60ec435886b90d5a213c5088870876320cc20d84d90b720ec4325846b20920df418b8325205a03341ff84b10ed6215c7f884a9093a3edc7c287de88d7106c26c846b08da13bc3b787ae88d336ec40f43b189b20ec423488e10d2e1dac23584ee8f971f2c0df8d6e8f971f6c3e58f6719b91f6e3e781bb0f9113963f587db09ca1fb43e5d1010f951fb62728023003a42b466e47db835a06fc0dc81c30fb61fcc7b387fa8fd3139c87944e5a36a1f8c1ae8443222a2084272880d1ece1fa40da87ed0d621fba3f4c80f0d622042272ccc710a2202c272883b1ece06d43ef44e590a2202c27288551ece411a272c4e510563d9c3eec1b50fb9139630b84e506fa06d43f490f71ece2102428c1bb1015208630d90451ea5203640686b90d7e21da406c8530d6221523f5d0f51042203443581bb036a21447b387eaa1eb43d44354d698b720c946b450fd80460074856c0eb0d55411e0da87eea02b0cd47d348638382218a1f5c3f302260faa53ace191a7a087c73341bd837a1f6a3fec221181106760dd87fc82b30cf453a815903392076881881c9adf06e43ed4d6da02a35b4131826b1add33763e381b50f91216e87e8cdc908b099440d91e51cd9206e13282731cd9139640d880709ca138c422485786b2215c838885a9037136c26e84d71035402e0dd881090c706ec3ed41bd837a1f22422c35910da41c4432481b86b200540138023003a04ec838880e8fff194c40d47e390c61f8c42281bb0ffd206e27c817f20151f8e3ff8863034a06d440d8f670fc540566b6910d04c209a46f84fb78c3e13e40ac90ac898b132c262848c9f03338467c82211a312cce25f910695ef2bdc2ff8b32966b120c23e859905be135257bcb3515ed3a5e2748f4a9cef0c3c2d84b039a3618d469b4af796061aec57b4d958c3e189c3684d8d86923d32591c27716453516082839500e5283678c84ab141933ae2a791a4997f05140068e76964b0adc7574a878f2a2a1a538d0771b3929b65368d9502ce31fa536c16302c23292514c14d1451284e27582aa94230cb474b49a7864a412249ec64d223d22ae5368d8d115628449238a6c918717a430a82b7202922ae4558f6714c522ae4d381bb14d920a62c48b250f25209e823838c8f77269453587bb104e230c53589a5104e1ae4531893d034a06e47b388aa904f209c4148a71142529ce2238d4494e329ac35c824514c5284e53889a5127a12b453587bb034a284c7db8cbe94e31eec53948c38372230a537cf81235d05e60bc82f89353175c8e84941829e05da49fc48b095e02242c98f1a927b1eec49e8a6b127e26a453586b1127a1eec921893f92821ac449f493d927a298c91e893d14c61eec35c9238934713a422090710bf63d6c3208c9306b2150c02791830906187430c91ad0a4e194491f493d861e1ab41aa893d065a490214cc20505311b7632786dd08dd223e0d6888e8f7729c44d18a710f761b045378ceb23ea283a675c1af0f7529c66758a70a09f0d3c82749a383e6298a49dc03322611eee6758a6d03e6298c91d893b134632643dd523b99d629b40f9923a99d733ac9225249894a191a675c65f19d6330453150098c361aa480486a4a48f06944d3524594de1aec5355243836a269a675cceb14e126a60da89a894e729bc53586b514e5490653581a9141d48ee91d8a62a47f0d24343523d927648ee0d989a2a47307044a0523780aa0e4c0378fb50ae148d616a82d70e4d48ce11980591e66035437e871aa46316243b051b1832202748d880eca45f29fc54486c10d7e1ae45458a8d1fd22a3a916c3db1f3148ae08983db018d0f4e02583d2a453150c7ec52278c660e542b84f478aae3d1a912c165005e01c2911c5550ada1df42828235176d422e2ab856d21163cca8f4c055006614d41c8901101fa47a2910c4a71e95487e7cd9086a43b00fc0888ffca11b14143c286ef214215bc15e807084a3155c1c98535211a2eda08cc11904a1486e02b8fa894b7025452d52198ea21bbc03851c789ee1b42551c557154505f6022817c91db)))) (q (q (ReplayFast.packedGroup 6 0x2fea184c00703fe2f7a183c1670c710b1e00381fd17bd0a360038bdf051a07f45a5428d821611c4146847f00d205d45ce816512910a36220814108fe11c42238145049b01040bb410b84b609bc13a827704be2fcc5ce8c0517de07a45b684470c920a345fc810b169507a602391bc821704c45ff810b17fa0e4c0dec22d0edd04c634087da821711142a082172356301c34087bb045a2ffa003c7ff000e09bc12f8bf305a22fba003c44103d21c3c37680070a7a14dc29d853117f22ffc6028bfd06f60e845b68b4b006e015c07f806f00d60e1c0b2815d1739001e0f4870f0dda1c3439e87350ffe0754222844708fe11c43ac8bf9007a04c45b68007053a0a845f781d304b20b445f981bd0fe62d2c02b9095021605dc1a38167020a01c41678bfb070e0e4c3168bfd049a1fb414bc3e10879093622084470612197c8b58296837b04c45b681bd022206f40f4875917f200f45c68a5118061ffc00382a117de0a741688bf30e1a1cd41a384cd08fe06541268207180e11f42388bfd0c8e18d449c8c9e849b0d4434e833e837b07a43ac8bf9007a2e3402c870f0dda2d2c07d9094800f04c45b681e90eb22fe401e870f0dda1c1c2f885050ffe06f45f98007040e2d2c02b834f048e03cc089824c821703cc085824d80de0e445fd400797fa155c7d490a1000e01645a58b8d0fe6074c1268bee837b04c45b681e90e1a1cd42208447068e06f41638b9d02be45aa098c7ff03d21c1c2f8875917f200f4408870d0e0204c4114873d068e0c1a0dec34703790a36220844700820a340a2413197e6204c60282d117de20745ce8163030a04c240ec041052646f2409cbf305a2093c5f7481183d21d645fc803d0e1e1bb44098b4a86eb132422084b906e9203e33288aa8eb31c3c376880f16da2044388876908821d6440e8b4b07420e745fe8ff50aae3014319856a903b00dc409c05723b12046022804f16962e7402b80ff0fc51d664078b6d006e2fec3ac8045009e2d2c5ce805702021f8a3accbfb16da1c443b4870f0dda132422084b90eb22ff42ab856d070e0dd67f783748eb311041d090a316960e1c02b8758901f1c443b4870f0dda1104025880f17fa0e848518b4b070e00c402b816700e1203e220804b0aae15b42b583870c663fd460241e98ffe1334220847f03d207740ec802b007a00c401b8bf916962db41bd87ed17e6296c088834f032a06aa0f4c1e9088211f423f85290a7a14dc29d8bf917fe30141bd8b6d211208a45f9868123560a1c1578bef101b0a844a947ff83d211f423f82b117ee1fd615189528fe700fc2218447012a459a3f7c2a110691fb6115821d17fd1fae5d0816516a11f9e23891368fc700c413a816521920772216c0fd078210b22dfc559213a04cc2df47e182321b923efc27714b11f761e38c4a880f10348d884068fb7151c8d547cd8a1614342e347cb878a313a215c42b16091abe3168af70f821ad43578af48f93099c1688d6c8f8f0e44476440789ea11ec20384d48f832bdc35c86b70d662cc23bdc09f01d1099e3bd87c11ee635c413b8da484cb099c736826484cf099c42247c18ef63dcc13782731af51cae2ac872a8f5f08d4853476f878e137a165c587046a429c165821285d30ba487d476d805a1d66080806e885b18dc1c8874b0eb210b2367cd291bfe08b4773463b8da21b3c31d868e8ed71d944ae88e30362276a3b2c8a110fe24840e188788eaf0e3c26f4755889a3fa224ec82f0eaa127441547558eaa204c41781a50fe91d563aa882f0276038c196819b0fea05343ee4755905e1f340dc87f486cb0e4c1b246cd812a042c202806101d51a6e01990068d2f00cc73844df807a137a31cc02d216512ce0a884b28c6f14d480843678a7a0d9a315c5891e99188e884813a8c13132431145ef814a3ef21b7c4e706dd07d68fd81f48b9f13d48ad4495892a18da147c28f009a04f21b3c03d06cd15a628585170c3a15d4924860e8a4700fc7fe449f8cb6127a288c16500e1137e29e84df03b513c629b8f0689cb1394277c46711f5139601b83c501f202da25ac2db0b2112c66f98deb0c5e37c21ffc3ff11fa25c40d889f887ff0ffc44281b912450ffe0df83fe894312c446984a110f912c625884b5137912c682584a1837e06d4449449984d209b470e437189ce0dc2247c4f909aa11fc0cb441b883623e2236c1d1001e008c04f815688d3335466d826319a5117e29b908087ff23f40da88a2876334cc77d822d1c1d0e2637c86f0837b058c163419da0ca06744c58911038226520ced0cd125505a62568fde82930514014814f0f2904ee881813b07fe1f9c403845f02760ffc3f38807103e05240ce886502560054013813f0fc6147c28c832d23ae21bc663883f1b5220ba0a4c13b100e0ffc3f3881f037a1f8c278886d0762219409585e51eee1d942f781b3109612841ac835b198e3d7441f84790292185415e8639071205a42b48fd710b10ec609d880707fe1f9c1d8845f8366212a1d8c1bd07fe207c31683b087ff0ffc40f8f67029a04ec27c81bd0c5a1f8c1ae8443109621bc30986b7198e3e1441f862b105e0c5c15d848f094e12ac26c85b910ca21643e084990eae21b47f9846887ff326440f413b903e04ec7b3845e876305fc7ae8479065a0d6428f8023033a0ec418683fe88bf09143e543ff88da) (q (ReplayFast.packedGroup 6 0x434087907f06e70dcc262863b82c2061449144c597520f145d2437396aa0f145ad418982e2110414d84b9099a132426280b10312001483f90e70e76103428680f106e6065c7ae8f53075a0b4c31d921319c6210a0c4c227043e21145e58b4517a62e647e5816121aa2f6a036c48d02121094087810d0716013c0b884410536091403682151002062410f8004842b275c4f481c1123901b6084810f021a0e2c0278171005603cc10a806d0dea02ec0c4c4cd033a06140c4819705a62e82400c185173101b610a8109021e04341c5804f02e200ac22080f30e161ba4400806d06e6143439d406d88820a6c1c383ad03fe211c02b852900d920065a1818513410856084810f021a0e2c01580f3000a024405b86f10e3e08521c5c44110020dd210ac0f3021e0434002885301220e2c10a8b5a871703cc0868441053600140878853012200b405b86f50e161ba442a883f03fe150c5d983730716015c1c3806d97320584036483f97960eb441f8bce90ab043c08680f308820854629852917d207fc1d68c59107f0e5441f452980ae01bc78383870a520dca429c091088245f48ab91290d3a004c015838702e207fc00380b70dea1bc4374871f108e084c5af885180ae01ba109c587046a084a423cb49173605840c2891c908b087c1118bc09087319c1168bda884b0914212450b8a164312420c23510691096087848d0212132425c83ed084a2b7458981bb13d51b16048821f05951096086810f091a109462583a708821b14420836115a606ec4f2484195d206ec4f946c596120d8458f4425891a1b14084810f099212e41f6810d074e091441f884316a60e5462688410d36109420c8b1910ce001c20648418212043c26484b907da2102421c10f0212132425c83ed0786210656e8b13035e41d40718a3c8d8b042408784c909720fb408683a716f22cfc5bb8391107e1b145be83c116091b165bc84c90b622c2483a84fb081a2e143c986c50f9920fe584907501c62b4c0d78a38907717cc2ee483789d60fc241ac02d229520ce08490328d4320cc54441938ab616242e386a10d3e425c2a188350326017c88e809d09aa18a482f9072906b150c1cb848d0afe12941bc9157223a064431446d589ce3e8202fc05f0da920ce53f86c1151520be27583ec90570bc478c857e90433984698821f1c15207e2a58688903b3acc704825f1d112046408892c902b1aec555480f9ffa003481947ff901e1ffa409c00d1fa120460d281a111051d6e2f5875a901f067c0d289468fff24a40da8a1e8fe706c445a47ed837222e23f0c1a510291f7623380b68fb737cc1308de08f97003c7e047c1829a47547cf479d835a22523b7d17313151d660dc88ba8ea708cc11d8e328d371a6c3ee8c528e7b3fac0ce47298e52316239ccba918c6112c627472998c618cc615470d8cca3172380c6ad0c6a46ea366c15f03391abe39c90b8806b00dc01a8b988d3b110423d847122fa455c02283ac8d370f0c3e545ff985e112c61245f1878e1a5a29dd1890ad914b60bb83128a2311fc23881768887110423d847107560eb41ed829a80e305dc0a1402f870e0a12002c443169600145da807107f62e7401781f9040a2f7c5f88bfd00ae155c2968bf907261444372850503de0a74150834317dd14b602b8005176a0fec5ce802f08820a147cb838704b60a2c28887e117dd01c62218005176a132c220847b08fa12e42388c050a7607e41028bdf17e22ff4322852d0c6601c414d82850aa20eb434483d907b62fcc5ff868f16da08bc407407197fa155c5a58057000a2ed423d847117f20eac01983930ade1df43c285050dda07bc03882b505422a841448bee8a772fc42218b4b173a00bc0028bb5088205940fc820517be2ff402b85570a5a18cc4998bf9050a0e1c7e24443800a080c5da43138882111c09f42c78a620a362ab856c800f156c0034005800a2fc20ebc6af0f8217fc57941a787261a6a085c1710339001e22284430a7e1d4a002c10b000e2f7c0e7844508860a34601856103fa2d2c01882c7068200142c485270a5214fc2a381dd17fa301438686330e6a059c1674005800e2f7c0ff81a7000e2f7c0fe8b4b00620b1c5f987ed0216075c38786f70dda0014386873d17fe0d041898bfd0a762fe42f8879d180900165f98b6d000a1ca22f8c44108e244ec02583db0f663fd229dc00717be0a3460181fd169600c408581a717e61fb40eb870f0e622ffc1c991930c6e2db45fd86cd171a015407d90c68627001c5ef828d180615840d38bf30626301c19f87ed0f750cfe2c485c886270a3460181a7099a132c2e5869d05e90a3614682c7834e2fcc0038bdf08fe11c41a381fd169605dc149c16712bd0a36085800717be0a345fb8351180e07fc5fe85310c6a15542b5877f03fa1c248b28b4a851b069c26684cb21b5069e146830d0526069c0238441088e04fc123847f08e204440bb41a785260a340038bdf099a11fc88c81a7058e0c26889819c858f001c5ef828d2232091c0d3c4cd099611f423f847106260d4c1a78c070d4a065c12281a703fe191c64f4293851a042c23f847116da00dc1638b4b06122ff48ed870f0dda0a4c5ce817502ca2db431c8b8d173a061407f8d45067e21e2149cbfd169611f423f8471052630143228633060e2e340bb80ff02ce3514443833f821e) (ReplayFast.packedGroup 6 0x449231bc0330c6d27664a389d89623012c916460989861822582c10f1ee902a601680a895ef2cd410d4af5890a3d82574c4f5227d1a460f4869095b3024c91946dd8dba17b2550c23b1e2528763168a1c94f713d49074a7187f209042df4a59829a3fda48ec35b06ba2472522ceab1c8208ec6ac4a1b9e3e05e4293431f8dc60dba18cc31f0632286a30ecd5904823aaa1b7c44106de139c78f91be82b718747ac8f1f02b528ee2be89cc9457216c3dd4a1f881e04ea50ac3490b5925ae0dd896b16550c861a08ce2863f0c7c1904a11863e0c6c53d48f3816223ca039c5711f6a01ca4b5c1bb036625ac0db8a2911f91d0607186aa863b0d343a084d886330c7418c8a2a86430d0418d83211429279e00b81f692d706ec4b549db8afa24fc8ef49d789d63d3a464c1b711911d8e663819c836706ec0d98970889f1d8c22742ad8c3e05448d182ac8d67430c35f86b3165d274e2f58b30937b3c4412c433d83fe189c19e90f0934f3f4c19d848b0335268e19d817f05f126861e783df09a925a628b89688cab19547f3496f836e23f24b5c1a3149525a628e85c892cf13b488b4959872a21d2073c0e501ce00a24a4c94715d206ec58f494793e6251c7b38a45034a2c7a4a3c92d13e524e68918438925b25bc0da8b1e925712ec267868a8f4b179c3d246db86561b6a494c8e1163d244e0e0891e919b244c46686b515d523864f988e103762ba2488c911164d247620a813a91c323847b381a51489246e356877319c5244e35c88cc92231ae457448ed817a3e42470c96f036a27ca469c50323f1233657786c1165122ee4f388cd15b22c440d28a3b1ece22ea466c9e703762c420c4c65902fe13e419d8fd30312173245dc1b512d522e645c88bb1bf608bc67448bb845608b469248b99a6a38441148ede8fdf097c3f745db89f209648bf85db242922d666b8da3044e3612459ce4104663562455c22719510a1e1438e471f02087c6f648a18ffe4132449c09914cd0e2e1c58e791bc209dc74f487f97322ee41368bd687170e2c6f9826b1d7d21f680b838d0bd921de0068017019121d602b8557203521ce019923690e30d6c1ae840d027517de2fb852690df0c3c87c45f789d2193c2fb868a8fff007c00880c88e471ffc391486d88824842435c14b028905ae0b691bd02d5219600c800d0289218e02380491ad9217e253885e8943091425045238a4605840b18c948a4731f40b38d8284ab00fc291825490bf13a47cb88271d2d217642e8d831c9209b471c485d90ba361c1308e3e90bb09e41318d8085870b0c4664859904e3d2a42bc61f1f160ac23c0c5890f011abe04886af11f5215689c8a708fb7473c3ed8d7c90a7007c00880c0908f003c6c8484384c62ee241fc041027920066db87f18fe209dc13c8d7c8fe336841408df28fc73ac46cb82811bc91f762a286888fb3268c0a047ad8a9e4012389cf8b11651b1e363921689670ccc25946f18c36482236dcf2902a22cf43d6469d8a2e1b6a31dc4d1030219241f9452d8c361a92294c4e7094a3d2a272c4e71ffd13168e58cbe891b38f40b744258cb20be21c5c25f04c638721bac21b0bde060c26a4373845a13921b5c48b08ee04540bb431386260dac6e3822719c90dae116822119f90c4e6968e05043e3972143cf81044e08b46e1427b9e1a299a109ce491c9618bc72241df992a087c644418988fa38020b8c47d0b223d6208cc66b0c8101b629a803906c500ee04f80ea806b080c1ec806c80571234220810f021a0424212802b006a01b45b34035806a00ec084810d167e043c0798013009e2d940b0817102322df40c48b3f16f20eb45bd839512d1062629b81ff16d6015c3f18b728233046434e41718212043459f804f16ca058425c8013021e2de407984c907e20dac08c8b7b072a246c4b381bb048a256208cd07f000a00c40ff800716d62e0402b823500d61c4c853403b8212043459f8031021e03cc26484b906ea0e2c1c383ad07e207fc83f8b6b000a015c03786e50dce1c241898b6502c200ec5c1811916ea061c10e8912823304c45b9825b050e04645b84035821a05da015c425091a04340158035009e14b201ac441021e04340368171006901b61428205075900d625c8109021e13241f8907f000a02441df810d01e600d403681ff031218ec5cc8ba7043e1f740d44189806a02445a28b4316b2087c05b86f50e16077c12d827b05022d440988b6080db00d425c8109021e13241f8907f000a02441df810d01e601b45a28b431692087c0c280b70dea1bc4385871f04262d7c0c48b59035314c47834189800e156c40287d9067e06a407187f080db12e4084810f09920fc483f8005021a03cc036818906ea0eb42ad833f01c609140ce4189a0fe00141df801306d6001c0c480570c7600d40488ba517322e9c10f8395016e45443b6418997362f945f38161030a0e5448d406d877e0dcc0368b9b100206221b9c21f10022e640c4c161124501b602b8035012202dc37a86f10dd21c7c1098bab02c201aa015c425091a043c084810d0716003400780130056013c0b8806d0312110414d810d021e03cc262800501220dcc34e81ff000e200405989230dea1bc438586e90e3e14a40b08b5f04262d22294c44105362d0c5cc852917352006400818516862eac3628b9a86e704340878372898b))) (q (q (ReplayFast.packedGroup 6 0x13bc72d8a5b03f23b742c38d671c6a1d4c2df40b3997201b470180d31a5602cc06b8ee4816732e40598edd01a634ac080806d152a380c5b683891daa15245dc40d78a7e07fc3cd8e351cb61b147a48eec81a702cc76e8cb91c0600c403680c701e604246b3805501a60e1c06b8ee5075201bc02585490dca03243c9877501323bb45508e5a81af359c76e806d1e923bb478a8b5281a702cc76e8cb916aa2792059ccb91c0600c403684ef1a5602cc1c388511daa14f4596821f1772396c2a3907f1dde359c8dc86e70e122c8c75740b380da13bc6958a951972380c01889f9087a10dc079810f07ee359c02a80b31dca0e2410f85b11cb61e6c06991b9048a1b944ea86f9035e035a1c4c031215606a2059c06d087a043c6b3843707ee03cc2778d2b152a14fc0ff879b1c6a396c119821f01b20e2405944ef8226031a271c30b1daa0f0c1c889e2874706bc4cb41bd8a9607342fb85b280db3bac5c28d2b00da3b741e289ea80db01b40de839b8406380a0dec06d07463b945c28d2b1dd608b45c0838716920e7429a8ed480db2e14695806d021e359c04780f3037a32e40168eeb040a3b945af8ed50616154414d8051070e46e437386e115d602d42cf81e71406138c331406d837a2e146958cb91dd610f41c3806d1ace03d444d83c71daa0e6c772852b01ea00b40fc88751c6901b65538eed09de3b942aa8eeb0a5610f41c381bd19722e14695909f0efa1dfc3c285050e921bb40368ed50aa201440f381f91c6a3abc02b90a1244a0a846d382891d0d13be65c8b851a563bac5ad839b162d06f65c28d2b197200b47758e03045a06f45ad810f1ace13bc57541bd970a34ac7758387176a06f476a4b859dd627e406381130212044476e8d67197203147ed82051cb63b94295839521161ece0fc8e34818b32e470180c50442396c04c8fbf01923bb4025842d1da916fe1fc85be87470e8c5c045b5970a10ae214842a8837106c47a40c59c062f0476a804b082e14dc65c803108be1c3c38886ed0a0e1da406285b50a8615347728eef244e3aba2dac04b19723f642da8387094601bc029805500ae359c71a81ff0f6620ca062c0f3085203145c685a29783380c65c83910782137a428ce031a5632e40168549070e2ee442881011dba2cb41cd85311dc92ee6701821f0f36396a428cd2b152a380c01680b30dea1c2c37481a91dca07fc4288e34976b380c1168cb9005a0e1c5da8edd07363b940d4870f0dee2bac6b38aa720623bb25dace03045a14dc65c802d02020f1405d878f8dea1c2c783453580da1cc43c7853500722ca40478eed154e359a5d9c0f916d92eae0ed87070a0a1c7c3a281fd1c6900e601c8f4306c52cbe0818edc86bf0d7c10283a8965b2a545978ee503522cb43874b2f952a14fc3cd8e5b165e02cc5d2c6f50e164202597c0f301ea10e46b3840503fe2cba0dec1bd1c052e761c78362971b161472d4b85a24223d25b6c38f16d92e0608a843c96db0f0c297908296bf14ac1e391e6952b02440478a951cb52d6e21e8edd02020f1447a4b598a923f625aac39507223b949148ed482fb0f141e18eeb02fa3b52069d05b0a7e034a5a9c3f913dd2d2e07b8d6696930f141e38edd073a3b524d8c9b11a552cf607f8d2a965f3bb43628e34965b1bdc07f80b2962f3b541e380ff11352bae04780f501652a96101820501a52a5683f8d66950f101479149b181fe32e2069d1d31dc90346068889d01a62242068c0cf01a226c253bc21f1a5529a656a8adf06c22baa4b5c1ff1c692046596896b14d506de0db881094bf167c58a4a118a1e14742d644e39dd617b411684e292f304f48d6914092df343c6f1821f1c8125b66878de3045a3aa24b5c59f16251fce8b68a14836f067c3f941b3836609140db890182be0ffa47bc245036506de0d98245036d23760d08900836f23f44b881a1036e06ca413c4a71f2e209c91048c988620ecc81482aa8b7b34ac2de8da6917f25e42cf896c90c3047c826483d95f6167c56e482d80fa02ac05888dc904b37fc694821f1cad1f4e05e87950296053c47647d18b3e34f22dec8532099138e1fd8e02863b068447f42fd8342235a0ddc3511d5d06de7b38a4a836701f457841a3856e138a03ec1bb00f9039e57a817680fb068c52581bb0b7a06cc03e8cc714220bf44b58693029a05fc412812501ce330c3a0882323aa06dc4169163005106de30986b722c600a441e886105760c72073c8c9104a049450882fd12d6184c35b814d036e3ebc8b187d30fa2235c07382bb063a23da412ca1105fa25ac30986b70d26053454a896f19861d044118825063a20b453b84e3150d20964b58a95154a21842718795162d01f62de807d0365208e09d80e30c4501f603e812502fe05344b78cc30e82475409d9163104600a203eccc712d62a540bf81b70c261adc0a68823104a297c45f84e31986020c8ea807d14d116f60dd8b2f036504ce0f681330b792cbe64c8b2e80fb01f48ba472f80421cba479c0ab11e51af635e8b2c952b0b0415d8a94966b1b4c57bc46b0339253e4a7836112a1138e271812f1efd288e2cb8af6943b28745114b298a5629e2357c2210d5d10b6019842c86cb14bc1b24373811e0dca553c10f154d1d961a08764964f1acc84c49a38cb2268a0d4c031035101b61e3806c9077186441d4b1f8516) (ReplayFast.packedGroup 6 0x1a7c26a40bb83f202e6701803901ae3bac1c08ee5000234ac01b822d077e23ec38786f7073202e405d8e5b011e359c5978b05150e47f42ae8fd28003000470183890002380c02483bf03f238d40ec8edd03523aba0ecd0591cb60efc1ed8ed5034e08cc52d8d668353015c2ab91b7072a1df43bf87850a0a1d2437690a1127648941508ed51b4e3a1c1448f968003416472d8585077e08840d48cb903fa38d42ab90591cb608842c2852b0b461e243c685050e161bec27881d90ad600045928fa8835314ac1df8f3d03510e061c082051c050e6e048822701710e0601c80d703fe38d40be8d2b0ab63bac1df822d006e23ec38786f7073202ec05c8e5b011e3c8c6b384050daa3b741f78101074232e20beceeb040a380c82c8e5b044214dc0be8d670a021c1c22f838082fb0814701817d1dba3abc1c082578062420438786ed03c7015c0dec105212905f608482051c06156c1df8c43188a0f6c8fe83df080a2c1476a813b148e172426f850d0b220e1c0c890090afd035e01c83bf1dda035c0de82031972078c77282571c6a0d9c6958a95005a05f46b3907f23e6069c8538ed50e2a0f643708edd020202d20bec02d01ea05f21b3c55519720efc1f38ed523a614bc163c53b1275095e0fc81bc83c708140dec0d70072380c0de81e31dca095c71a83671ace41fc72d821f1a560f841f382ed1dba3b54398838f0f0a0b1a1b3ce0303c63b9412b8e3501ae3bb401c83bf213a1c54370874905da34ac54a803714b90bb629883bf07c20f9c76e8ed5007a2e7212bceed03c63b942aa8e030a6206f406b8039077e095c72d821f1a560f841f38edd1daa00f41c7853b06c5095e0f180d720fe359c6008d2b03fa02ce7728039077e32e407a80b3072a474c1ec8edc83c706f470180d71dda00e41df81ff1c6a078c72d91f3043e34ac1f083e71dba3b541c0853d007a015c1c88ead2125078e01c80d71c0607fc71a8eed077e163c83f8f4d1ace078c6958a95006e03dc0be41e3807213ac06b907f1ace3bb46218c4507c20f5476e918f222a0ba41fc8ec9031a26420dece0301ae00e41df81e31dca14c412b8e5b037a34ac1cc846720f506f61df83e107ce06f476e425783c6035c7018ee50a6200e41df8c01042234ac04680370f1e02e20f1ce0301ae00e40f18e5b1dda081c0ff8cb91c6a47cc36290a71a561c541f3870903b63b520f1c20701ae380c83f8d671dda32e401881e31a562bac37a83f5213a25aa0f1c0d720fe359c02a803907c20f9c76e8ed501fa0e4486340d79dd6035c0f182571cb608841cd425784063bac701822d23ba34aa0e2c0590a6e160c1df90930e2a07141768ed4838b1d242ac81c506ae00f41b3877714a211242f185d104b63d1477741e381ae3bb47758039077e32e412b81e31cb6089c69582051dca14ac03682051dca0f6c0fc8edd1c6a0e5491141e399723bac2c18039077e07e471a82051dca14ac03683591f2e0bb469582f30bde078a179c02d09ce0f5c1428edd070e040443a41e39d5e07e471a8c43188a0ba476481e3047e0a8c4d642579972035c7768eeb0b0600e41df8e030a6e08b469582f31c6a095c772806d05db0f6c2718edd14e2359a12bceed00ae3bac06b82211cb608b469580310a6e00e42838d670482294412d809918863114757827704be09d47778e871b4e15042eb8f0905d60bb40e885ef0436127426a85151f9a139c12b450780720d7e6228c4309c6042404c8eaf066e0d7a271c04b14b50d7e76e8eeb1daa18dc1c887511f8e1bbc9128da6866f17bc08483df048e0ba41aa42f39dd6035c70182211cb608b4695853719723bb401c83bf03fe3b942aa82f31ace01b41ed8edd231e2d4a036ccb900da3b52179cee51a56026410d850d0b2e17bc621810900c200ec36c915d222a0cdc0bf8eaf05560bcc7e184e707ca095c2de8ed51dde367c49940d79dd60d7c77280d70712035c7768039077e2ca43c6874b0df61e242828c43188a24ec76a81f91c6a46dc5db8edd23e608fc1e583d707870ba476440d781ae3bb21ccc0370e09035e01c83bf16521e343858e03035232e43c48505073238d447d909d01ae34aa1ccce03035207f465c435f840a0d7a1c4c20319710d7e775835f0703081c65c435f9c063bb429b8039077e4204388850714f106f63ab8ed482fb42748a980b481af48746b340b3805a023c8dc9151016901b68e9893b2312427a01cc0b3040601b405980d71a562a5470181bd1dba00e477289a5043e396c83f8d6717663b542a4879a807306f476e817d070e380c03680b301ae34ac54a853f20d61e6c76a8e5b043e14f41e1803882fb02cc06b8d2b02fa27aa0dec0b3022a228c0368e030166035c69581bd043e396c83f8b4a837b02cc0368b81073a3b541cc81150872035c69581bd154e2d2a0dec5b11dda06f420a91cd0976133c06585ae837b41fc5d58e5a81af044406340b380da32e4059854b0f263bb40698d2b01ae3b74438810109c60e1c1af8ed50536128c10281f9075a3b9471a8381108206f42c78e5a81af01b405980d31a56152c3c98eed197241a472d82051dca0e241c380d70a69161e14d8f6b1f2d14d6451806d0166034c4d84389816601b42a582051dca41a472d80d31a561e4c7768cb9061610f48e980d781e621043d940d38a961e4c7768fdb0092)) (q (ReplayFast.packedGroup 6 0x91454542ed840a081c43782ed176a2ee41228ba1164a17bc1cf81d909be0fd4208804b0afa26444d891a707222c225dcc0b50ba248ba05ac34b01692ed63d986f50bee03f45d9d22f048a232a538c8a300fa2392437ccb11112416465b858314e231e40848a5b018e091c88e912f10de0cb41fa823f19592eae645822d18e52e960d38ed492ff14ac4bf41338b061a5411f8132974321bc0634b9d80ae0f8a3c7c78f199e03ec6394b8d83722caa5c2c4fb020641445954b6d82de0ffa52ec5ef0b9631ec8738a5c96bf08fc11e86cf21ce1d2a254c4a509520a125adc19503392c5603e892295bb2c5456e86b916252d560b7819c96a733cc64881011c5921be275886e969713ec5a4caf1167701f44fc4b378372069445642c7818e0efc90e8ffd1112012c1634b2f88763d4421e4933a25e439c4994b2d9d0634241168dd292670cbc499874a9653186c36b4b25a0b244ba58bd14704111fae3f58c2295d72fd45e14aa78bf2188c2fb883107312a9631185f7106219aa546c1ad14a502360468a84951713ec47e4a879b0a35c41108da294f3390475482211bc529762af840e846b38b472882351db5291e8438fd5041100ee030803a94170ecc0324a099f92484a4accc97046232b21c7c38f12b100e648385f512160e4c49d87310f0a15b42b885550071278e7558e41046a180a35fcc970d7e32da163c9070e0a17d4485855707260b1a4eacdff0442395a4d8ced11c5609046ae40f9996231cc07c8c78935b3b9c718823f1d8926462e88e2c92ff18d47a3483380c220ca428c851191517d62fa8ece92e73b7c72982271a4925ae1c78ecd12b30e54657438f871e0e4465948b391663892499c23d0e2124360168958921714ac2988dfc920f1bec76f489b800a2e3c1198be0911731e41198c969113322c65a88518442325a420cdc51b7a08cc6a547b38bc63b623d5cee11ca608ec6b0478f81ee03fc63c46998d3233ca3c6cd2919f608ec66747899a5233cc11a8cfa8eef3b3c69082271c9d1d5e770823f1d851d4e77082411ac11d2e6b18ccf045a352a388cdf51d8a08b468f46b78d321adc1168ee70482358a385c69f1c611c162df8e308df737ec1108e528deb1b846b146e99eb2191a370cd4b0442354a36acc97196e08ec63c46bf846a324235ec6bf0d7a38cc1188e568d7f393476382351c511af611f82391c411ade6ff82411a951a7e679822d1b791a666948241199d1a3676c86639bf208b469146379c5a324407e8d508bef17dc7198e21047635422fbc5f70ea608d46b245f79cae09046a945f59bee088472745e39ca208846fc45d19db609046af45bf9b7a088471045bd940a280435a89f88b6742f42d986c10d7228222d9c9fb0d6e27fa2d1c55b18f5159e2fa8c928a77156c2ae864682e3073432081710c8d14d62b486408a0f222c44486b1110505c62a7817088cf1dcc34c41e383c6119c59586bf166d05560aa82ae8267156409944f189d640da271c4eb0d19137e48489070d6223f2233c6c10d79112623e84cb0d450fd685a8a8c87c700b4037438193ba0e0450043cb879627ec50486b1140d0f2e5059020878728048e189f8874328144fc86b11405017e04f805e87371eac486890a817702ec4be4399994e3d6432384750acd0e265458a890d762a321c0c6c113f10bb67558ea91c4a3564752858314e1078e8f68af083b723f448286b51211076686891c1211e2cea0d4c90711fa1aec48240d7988230dc2258ba0817725fc4b940b982ca350a05ac4fb15e1000e00180d8811b232c2148a88807318d475540378a6e3cf422f4001800200dc1028ee5040632e401c83bf00d234ac54a802d03f238d402b808d07b23b740808395016a4544037408d80720efc0008037040632e41028ee500d234ac54a8ed523a614bc07f908280d3080c65c83bf07ce081476a8ee503f22a942978033127638d475787470e621d4402b8557211900de701800100720efc0348cb901723b740468e5b017634ac01b821f07321bd43858f070a62081c77240bb83fa38d4701921d1ace081c772855705da3a14799408d8002035c01c8c43188a41fc60082110166359c695808d09d60f8c07c862b1daa2db477240b98002035c01c83bf188631141ec83e107ba3b5469580b31cb6087c1cc846703b502ce2c483750ca619643e685ac80d3380c0008039077e01a401880b91c6a02ec76e80b31cb606a4695821f07321bd437481e31d5d06a602b8031077e0f9c76a853d07220d8c3a886ef020a01ba059c00101ae00e46218c4503a241fc60082110bde359c6958023014602cc29f855b1f9a18aa05dc0691c06000401c83bf07b20f8476a8d2b0a7a02ec72d821f174a0e6205dc00100720f8469583dd01ae16246218c4520fe08441ba8d670146194c6c680b2817301a406b80010b1200e42b0833f0b8e0ecc05c80650ee607da05cc00101ae00e41f0907d1a56359c0ff80b2800302e41c4803901ae3bac1c08ee5000234ac295802d017638d40d48edd020225620d4c3811dca02ec71a85570072035c77580011a5600b41df8c43188a06a46b3808f01ea2d7c05a8ed50dea0f2c1eb83f5176e3ccc11e83c31cb506a606b80391dd60e0477280011a5600b41df8c43188a2c148fe90e71cb60e6c37a83f50e962edc49d82311daa3b241e583d70322) (ReplayFast.packedGroup 6 0xe040b285f100e638ac1c38f970c020a12029c00916920f7c08984fb1c5900be2f6864103c5002602f80530f760914079803d169203a4017810d021e027c8738597058e0c2c004813309f63b62099c0570bde14ac39981330c6a00b41c0887516520e541c98b271d9620dc2c3400989f60022185c4fb1dad0b1e27d868c805f014c02f80e9048a0bb40e880f3007a0b1c101802f1dbe358c65a8ea9048218d4773838110e616547df86411d9e008c2a784a90dd100be01e805301e6091402f80e9058e080c17685ef06f2426c7df800f066e254c2e8852b0c3a00bc185863505460a841c08e7b06861902185cd59047a3a82017c31705c60c2c31a82a107021ebc6aa8641005a21cc1c688751cfa1804017430b9a1e308c399802d06160ba230ecca50e620a8c1718cac8ba33584753823d05423b0c1718e80866f1dcc48d8337164d0de617687530d321874385852b005a18d443a8381070e0e4c594864113622c9c2fd8284858f1eec45c86b712d903a612282ed16920424089905909f6174202fc0530f760914079803d16920bb402f8a2b040603a408784fb1ca2415469140e98f7625cc515888b116618d41c086410a9e0fec45a816500e60e1c1c987771f2e0144300837880bf091417681110212044c3d9888a80a700f416383df016e1eec38290e71266014c7548d2710fa26b4171832b1219014e10190e70f761e0c3ab83550406439c897809f00be0cb4171832b01d2254c02981330e620ffc07f82f103b51cc63988ca48eaf3a9c3ab82e306562034740478390fa349429587829267027c3dd905716be1c441968b168e0b00f416383df016e1eec3828d271ac621f411e8ec505c60cac754890d901a3a0a382c03d058e0f7c05b870504060d54483c32d0f1e23f445188f7834a22da3c1c87d0f06015c639478390fa414455147058e0a1eea05bc099073e3cfc01f8208811f023c07a91b9016e0e1c1df843c87030e0431cc07d15f10b1e1638a2b040600f43dd89730c72349c65a8ea90c6a0ffc07f878290fb26d405588ca8c7325cc31c83ff0e7e421c4828b8d1401203e407823119f60404728480f9d82040468f4783920a168e39f9086860f08cc67d42c7807a0c1c04a8f3f058d0f7e4d58a7087af070c0dc89dc858f0b1c3dd4307860e39546b1823320ad0c1e01e82470682031c42983bf07ae080c2d18057101e155c29583070c6a2a8c2b5877f0f061d2439a893b0b9e0ffc0b386f50e7e05bc167922b07be421c1fd825b104e40645548ed2860f14ac6ac88b31c820c1c845922b072a3a92407c03d23ee415a1ebc7bb120e1b842958a7900b2155c1a08635154615ac7a388410efa1e0c28287351f520ffc14e82a102be38ec167825b04ee366c72c430b90ea0e1c1c98ea307ae0c2a099c52b0aae34a46879051026615ac3d7877d054214147d447af9a120b8c68f47339a1e2434752473185423272385ccb318f2329465b852b00b218d41208aa28e0b22e433186b78f761d2c02c890b0aae18d4551856b16be1df4388850505c63ea41508b2c8c7318d482882271c81168e6598c9718f225fc65243379f2621f2183cea704a23a8a01ec205040e00f464883070f761c2c08985cf1c590c1e123803d1c4a08146de8207192238c41a087bb0e161c1404c8ba1164a3f1c0ec8d7f0c5a059413a82cf0e6645ea01ec7bb040a0cdc103803d196a168c1228307021e226a183cd27145632d46fe80311d521d2c1838fbf0ab631ec791800f0a06196408b84311f32059c0ce8ecf0c721cfc29e86e70d4a1c2417181dd04be2cb2183cd270d9e427438d86ed060d168e10283371456074401e8d27040e32d42d1873b21ce17bc28685150a3e091c8978d27187630f439887af015602bc1d086b713d51ebe0ed84df0afa2ccc7e6843c8e63349c76c810103b6137c47e857d106e16d22d1c20514561d2c07a82470b46232a35bcb331f99168e35b89330b450cde103803d196a08146fe80311d5230ec61e880f0212296c063804b008e0efc7678da30a7a09d40ee87070e1e1414398836307223b6419b82e71caa1ebc773480f807a081c65a880f0226226e2e78ed8901f00f46b18207196a203c44d905917423b9c897824107e9226e72a823301f6232a407c03d1ac63aa4103880f19691e463c8876a90df231c03e88908a031404383845e807b00f43dd482b9056348c07a8d5e9057040407e8cce901f03ec1a588e48f67173c37acd5f04663942176c9b500fa29fa01ec03d040a198c51582ed0ab631ec3b9895305420a8c59682e30e21198e6f1822d1a1d0bb610282071756015c51586cf02661c44176873b0a1a14542e78663021e017c41583fe8b9f041427d88fd11ee27e2176c205040e1adc3c78bb281cb222482c8cb6807b0bb4089872f10a600f452d8095008e0392173c113080a203a072c015091a0ffa01ec2ed0226031c1ef8b11040e081401e82e720b2156c37a8aeb048e0ffc07d816f114623f44658fc7034a226c04b88b7202a3c840a680e485cf081410382ed02262c4401e80c707be1ecc04c82470b2e2e8459281d90afa10ec2e782e706a91ece10286f50bee03ec5d9403d991632944448caf18f214dc82c8099007a32dc7e38a5104ea31fa176c2ed0212296c123911d1ece0ffa176c205040e21bc176905914f21ecc37a80fd016a))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc0468d0080b7002416380f9018e016c1f08009048e03e42ba80c707d20f540be80e50b5a162c1aa8407065a03b20bec871048605f207cc037216e08d427d80f911f90b1e2fb80c705270fd42fb90b70012090c2d38293154e1902149c5f7154a42da099c6a90265095e002884516e9032e49c823f0976133c06542438be61b7211fc5af0b1a24e20f5c8e5120a1b0447e41c5926a1884312817d8e5e2a5c0634171840e0e9c8a6405b84123f248c6805a81f3041490e86be81cb151c85740ad9bf6349410f8e52807737d4726821f1a3d00de1f084ee805f329c7dd4009801207e40178e03015a002401d802f001207fc77280ad1dd63bb42c180f9006e091407240f9805e00240ff8ee51dd602b4000807d03d63bb4000807d02e217bc08481131ace3b7420883f915c103960b8822d1a5503560cf80d4815b00240fc80e5005e3bac72d85850012380c1108037800207f41228cb9118200dc1df80ac81cb00240fc802f000201f472d8eeb06e6380a05bcb0b161a1aec5844075834a28d201cc3d711c900be0048039005e00ee2b0846718f500be00481fd03fe00e40fc803b01e609145d987bb169201d436788b90aaa242c072874b04861c441718b2d005e37f47548cb50062097c31a902e805f002401c81f900761eec0ff8245169201d407288b912161b3c2aa802f0bbe17bc0798bb303fa198c5d585830c6a0e042b58b291f921dfc593878b0cbe17ec2d080b71221039608782c6816f2d2424886cf0e9610544398b1d07f216e41e480b1140901d601d8245001200e40e7900d0a1a145428f807516521dcc0f181f709e221da03ac00903fe00ec1228b4902260c2c08480390bde1044806851f0a2a1434053802f0bbe03cc0fe81cf164e338c8e28b1d1dd217ec2788fc923fe22844888add20ea3fac24983c91962012e4398d5e807700240ff81fd007207e41ef87bb00961b3c45c890b0aaa00ec6fe8ea9196a00c431a856b0efe1c248ed825f1d060b8c1aa403b801200e40fc83df0f7607fc02586cf1172155448586630b0618d42b5877d0eea00ec3a580750d262ca42e683350b760fdc798403b8f761b6401d832b07ee1c4434a85ba80eb002401c81ff009607f43c783ff0b46076a025c099201a01b41cf8ba1018e2c947e3850d0a2a147402581d903ee227c32087e90c1d00f641580f88073002401c81f9145500e601e80390222044c44d8cb4807300f400487bb018e0efc0fe8cb503fe07e453c8edf0c6a00e46b18a5b009603a47674039807a002401c824703fe3b7c0fc87bb00da15840fb8a790c6a0d0414e81fd196a031c1df885300aa01d49158ecf12760e4c3a687510e6a1bbc16482cd244a096c0af8717150d01d676f8ed9072a03f405b85c311dd00e606383bf0f7600f472a80091dce07fc0fc81fd1dbe29e465a8555121618d401c856b2456012c3be8ed914b61dd45508d62807b05f4122800903f2002403a81fd0b6e00f40be87bb018e039437d83bf14f218d407485f52456012c0e28a5b0dc1071637d85e301fa0e5405b8a0911dd01d60be8245001207e4004803d0f7601d40fe888880eb031c1df87bb007248ac0258a5b00e905f600481fd07be044c0fc87bb10a2173c2f141338ef2078a062c8cb11f216e4484407593aa1b842f1918f01fa4302036c00d21c900f60ff8009807a002471a8eeb00ea3b940998e5b048a05c469585ef000205f47018203038a439c77680c5197214ac6228c43000221f405580b1047e23d40368ec905e60ba20e2cd2b1972359c07a88cb047a241c764417d800208b406241718a564164063839f1dda0efc025803f00d904ce71a852b048a04cc11082271c0634ac101804905da3ff48458d6682670004062cd8b14d501d601e8245001238d47758205040e380c65c8eaf0a6e031472d80751a5608b447d81330e0e359c28290e702e1031629b8221018a117c6b3870704ae141438f8edd0e8a3bb417391fd160a34ac19a86af04623b2203ac0571dd641640638ba11dda0d7c6b38241038900f60048eeb000201f419b8d2b007a080c0be403d80120cdc6958e35007a3b9477583791d5e32e4016852b000201f453180ab10ea0e1c8e982851f2e000403e8a7100ea0a4a1bcc009066e34ac000807d1dd605f60be8e02866f002401e800100fa3bac19b8111040600fc1cf8e031cb60dce1108a62866f3b942958e350412012452d8d6705da155c845856d1cb61df482c8505213a3bb2176ccb923a60e549158edc807b0024000807d1dd6081401e8e0303d734ac0bec22d14c505c6776872b03d60a8476482e31d0d04ce47d870f0dda1bdc116803106e6023c76e40c58442140201ec009000200f46b3810900a500f60048205040e38d47758b49007a044c1768edd048203140be8eec807b00f400040b78352138c0ed405f81323cfa029cb49007b06e453840238d46166c7b74009807a00247188e2f00a609143dd802319e61a7c1018c911c4a18d407f8e251922241432083fb1afe059444289370916421a011c0530f76091401e80091c5e38c405b80c70b7e0efc10180491e7e32447128ffd0046025c31a805f0c6e48ac71580e987262b3c49d405f9aa238bc5f188cb120a21cc2fb8e2b09520f940b84053807a00247178e3100a633cc1ef80f30f761a7c1018c91005e38941fd86351afe) (q (ReplayFast.packedGroup 6 0x18d40c9891d008a3f242c691cd01ba05f468041218f7600540fe81ff03f200242c485610b92171c233896f015a18d40908431085e0ecc680840f1f923cac0b8c2cd18e5048600a81f90f7607fc2b080090b12171c23380ad12de18d4122879301ca064a08ac03306c9040e0728654803b00747d640ed839e16242b087cd0d3a149a06ec9cd1f924442022cca70c8100be0768804802b040c01780150012078c2c481c4805f040c01780450212091a022c103005e01140888246808b040c1238009002a040c017811520b204841df83e7008a2d2c7168ed701ba32c40d38eca808b0114326802f024213ac345800907aa16a400a8103022a016c102855b067e10bc829914d0912121c12187550bfa0bc4632918302e229b427d87e482e3074c7168df91d4a1fbc73f412180120054081811520b21e4c4148f490a92151c495905308ea121c83786a123ee05c406e41158226091a017c103048e0454086802f008a19340818015001208242a5879309d61a2c1fd8feb15ed045608182470206011408a80830241064e57c807d140105c61d4838f15a62c2c3608b08822b045c079802f008a193408184f70012005408a817110520efc27583d90d16064c35081eb016630e45a88c3711a61b3434b4235a0f224ea0f5d1f7041222cc1fd834b0c6a3fac5368960832700bc00a800902e216242e4855d020601148438af6832308cc0d34171822a00bc00a80090862033e3c9854b041100be08180150012081c2ad833f032241fc202802f04ae1a840f58b53019e081c0b881ab046a11c47ef41718ab6453419f8409081610140c98171095608d212bc103005e081c022864d0c36095c345863d060f29c411a8fdf0355095e004867f235e022e11a8a70805f002400a855b067e0644202907f040a14fc022864d020613dc2c487bb1e92095c4b78d0109d60aac4eb84fb06960d644248f6f005e4534900808b072d064600480150ab60cfc022864d0206064412342f3897619fc20784750dbd0bb63c781ea8323156c29f85891e9213ac1d9842f08621a2c8a6805b0bf600bc0098fee82fb41d45848b1308322c62090c8d3033902de1c780b6820744b402240dd8dea38b2045c12101b901160458009002a16240be87810b96171c3e6855d008a043408485ad0a16275c32384a90411011600a80090b1205f42e3855d0a3614642e5840923fa1a743e687810116046487785ad0a1619fc2fd85fd032220bc0818fef008a08220c8c191041200fc52342358eca08d43c8417d82fa022c00480150b12171c2ae8781210e0b9e12283fe82fb005400485890b8e157c2e582e7048d040e7cb882f0f2503de33787e6811707646718009002a162412287bb0f02172c2e390b703b6157c285808b23fa03dc101817d0206348c07f8cb082fb025479f40f7802a338c00481d90f761e042e590b7048a076c2c485c70abe142c04591fd20fe03dc90e8d010207040c5c28d2481ef005400487810411033e407895881170ecc275842f081e0f840be909b05da02ac122878f01ee02cc7df8b8f01163d9c067899681ef210410f80f71aa50bb66798b75199e02cc18342e987c23f742a4879285cf1e9c28542cd992e087c64540ed80fa212202dc35b06ba287a00ac05b00120054163854b225e03b2163d07f123a163c0e88f6f0dad03b6004801503a2163c02d907f123a03b412388d3041203e6041819c81db14fc8588f4c811b163c046405b81da016c1228b2680b703b41228015001241fc48e805b0b1e074407c8ce281db0054004858f01da07640e2c0e50b5905f6101878e81db0054004907f123a016c2c781d101f2002400a858f201a1eec83f81db216e03b434c40f981ca03e2045c017011503e61cc864080b7081c02d80090a7e00542c781d120fe16b448e82430cd50236329837480b7076467180090a7e00542c781d120fe298448e84eb00b602341e68245216e084432980a314f610ec2bb8f6317c630fc1208b90811b00f408b81da80b70024600801580b6080c046800900b603e40e2824500b605f400a808d058e19041fa83fb0d7e1e2453680ff02de141a163c05b00920fd47fe85f6802b0714046800900b6152c0e6817d03223e4c3208fc903ce17cc122800d001e005402882c7139a169c2c6843d081a10840758edb007a031211ac1bf0ed50716046805b001203e4593805b011a091c3dd820302fa190491783fb0bfa278c536834b1fd6257a0c8cf93206905f6102805a81f3152c27b84491fd23f9c25e84d3142902360468245011a03e4087805b040648bc35f85cf046903e604685f7048a48ba046c08d048e44bc07c409d8b4e3dba046c05b0092296c004891d0bee42dc0e2838880b7016c122922f0f7617dc084810f021a34042e786be80b7091c897800900b61eec07c817d059a1e2404684df01560e82046c05b00121eec04680f902fa0b343c486bd01ca095c12185a709d60b9c1e682e901fe1afc10390a50c8219bc26a809d0322451a174c7d70faa0b1a173c8711a020b1c27d8866859b039424e83f50486169c41882c7823219ac1cc417d848e016c3dd882501f205f43c482c7087a15f48778641127e0ffa163cd0109f60a4e47989f882fb232c5428a89151e02bc34a8d1f065a286207cc7bb216e1e240ed80ed815616f2046c0090bee42dc07282930f76) (ReplayFast.packedGroup 6 0x7e47018531048a32e400485890ac200f42e484671cb6023c04e88cb141608dc0fb83331d91023e0188015001200dc695821f20f61c3c37b86ed011d02b600a8cb901ea015c0048bb7106a1c6c1c391d30dfa0f6406c83f7086d01ae00a8009000200dc695802d01ea2a541208057214e1c6c37686fd01aa01aa030c55b067d016e00486e50dce14143a481ed09fe0d8c1df8792803b005471a8cb90012016c83f82451cb6007477280611dda47cc0348d2b152a21f41654069802a00241b380c680c3005465c805b003a3b940048245000201f40308edd013a0efc7578209020a059c0348d450d2e34ac3758ed5030a1cd47cb8da704b60fec6cf82ce81470efc1ca8057002a00245db81a70e363b5437683e70eda34aa030d1fd1eea10148eb9199067d007600a800920fe396c1228e3500ae08147578e03003a3bb48f990a70d8a1c6c69586ed012a031c7e383e707c2369c76a8edd0722489202dc0151c6a32e46b3824500c23b7407e805b119608f41198ec91cb60cbc52e409d802a3b7465c80090f26031c2a48d2b1daa0ea43e3405b802a016c6b3406180c2091400a8d671c6a32e400480a31dca02b47768241013a02d606585b0815b005465c8e35048a01840518ee51ace31146218009019e0efc1ee83d901663b540c88e5a814700546b38057001214fc1028eaf1c0600c40328eed047e090485383e107b21c5438d8d2b1daa1c2437680f50a7a0774161806a80cb14fc3c9855b23160cfa030c245002a359c71a8cb900c23b7407e80651dca28248e44065848a00546b3800900b633043c040618012039400a8eaf048a359c71a8cb900c23b94104864107f6369c0b280651dda08fc120809d877e0f645d24065802a3b9465c80090f260ba41df83d91a563b5407a869680c3005412280090afa0a5c69580f5003a016e7768241119500763c081f30c55005600a81fd00c2016c00e800920fe1eec1238109021e25bc05a8d0080c301941a0805b002a00740308009013a07648cc91e303ed027650885b10f7641fc0ff80610c5a19040728fc90ec248c428a81f7053a187c32384a50c1e096c05183bf02e202b4412896f0aaa0b2407487370ed215c42b583950a6234041ec8df680cb016c00e800920fe00540ff8061048a1eec04e8f6d007a01940ed80b723663ee205bc96f015a209431a8b2b16721a5401d8331151901967b6803d048a41fc0ff85c30c3e03947e48065087a031c2d78d010b1a1034210409d8f76091400a805b003a002483f81ff00c23fb40fb85650ac6142c49a8065216e076c04e80a3a31a20ca04ec3bf02e225bc05688250c6a2ce407485b9163618441ec80ff1a410196275824503fe0184323864108e219bc792915d01d61844574835480b707e400a404b8b1215842e383331fd9011603e89e4807b16244cf401d802a07f401e8045003a076489781e2807b005400480e5008a247400e81cf007a3de4081403d8c5a011448e801503fe0074025800907ea137c2d8809d0daa1eac0ac83bf007a0f6402d4045802a07fc00e804b001216242b0833f0b8e01141c481a903c616b42d884670a920ecc21780a3052e01941c1833301da02dc7288d5f046e3b02076cd61196603f476b40a3803a011402580f6808b00242c481c5003b00740258015039e002402281ff048e028c48e80ed1eda24d42b1862103ee2a5c87140ed980242dc36a87ab148a18d40ac80c68147091c2c485610b92171c7b68037018e282c7d64045803a012c176878f0089016e52286d5024218d40744045803a012c0f981da803b00740258246803b0114316804b002a002407280a30c823f242f985fb06f600743cc805b01da3fa420980fb077e090c4b581eb234e2c22121cecb196203a476b41eb92d623ba07dc4211962357c76d80fb018903b60e785890ac20cfc22685c6808b012c00a800903fe07e43dd801d00b600f4504809d015a34048e48170803b007437889cd0c460f6407680ca803b3f240e7843d0876169c1e684150ac2171c0228f870666007207bc78f0351037620d88fc814707fc00a409d839e163c0ff82110bde028c07b404b802a00240ff81fd048a027460080dd245e1b543d58a450c6a012c0acc3bf07ce03a4090404b802a07fc04e811301ba00246008245245e1eac522863503fa03cc0e785b10a16064c3d586d500b600240728fc9141201147ec91cd024205f4025412183d63b4206ec09d0226091400a81fd001216242b085c90b8e03741ea8a0b20a607dc23a81592176067206ec015001216c43c9864d0a8e018c495868b20a612fc23a9113017305dc0ce409d8f76091400a81fd03fe07e407981cf0012048448e922f01ba090c05c8435075228242a48ce303c6027449a42438b1e086c2f780a301ee338c0f185a9058d03de07286411eb216b433f80f70c8d02e61df86d512de2094056863501d207ac1ec83d11a0210447958395160e190403983f902ba02e20f5cd5d0476393a06ec245024248bc48e87bb002a07f40ff81f9001207ac36a896f015a1e3431a80dd070e15c43c286ed2372354c10f8d4a81bb002400a81ff048a048448e81eb0a1616c40e780dd0a920ddc3d491570ca200347ad81f7229e338a0f5c50b0b62073c2c7821b008a246c4f340dd8012142c2d8824502421eec00a81fd03fe07e40e7896f015a))) (q (ReplayFast.packedGroup 6 0xa9412b807d00d61ef42b987b10c960a9412b807d057d000e152825700fa051c3a088e9054a01f412b874111ce2204152825700fa000c7c28187062e1d720a3c2a509ba01f40a3809315062b5c3b38ae4828f01f415282570c9601ac0a388e080d73e14663831700d5051e03e87bd0f8615cc3d88771054e3da40a342bf9ed20afa163c1b9058b0a9403e88e5058728a412b417b80fa095c15288e5095a208c0bd42bf8f6e239a15dc88100fa234406188d4857301f454d80c315710a967b382568033003400c814885332acc35d8ab08177243c05d429790461f3a12bc1b500fa0b9c4af4243801e0842120cd1d0c66350211fc5750a6908ee01c8724846b00e4348409d80fa0272025c2c5009501964a380648467118442f42178c32159a0f6c039042d07ae01c831483d30f9c5ac41dd8c9e20ea098c0390261073e01c81e88293052409e415b88fa056a0e2c4bf0c7506fe01c829882d701040b541798cba05e201ac035053506f62b4900081fb15f450440158d5a005201cc3110071032e06580fc834f06d450341a3863a29320c8c14d235105c6403807d109505661f283d2803b458401440038c961ac47c28cc7062e007403581b90f7a277c00189d8828f2b5420f8ae2803b007447340eb81d606940d688a881d726740dc88bc81d32cdc4c281ad11210366682822d1b9d00e601c830d1691023e519807d132900e6186808f061a00e48b98cc7146a01f44cb40d3962a257a01cc0d300721acc06c89530c963c3c3e2874306360bec0e0807d06822024405892301d2064c0e181af14e2342c4cb40e985760d3206cc03900fa034c5024039861a036486f884d109e03a4685803881b30c3486f830d01a6076406c84db03262bf44af86130936192c01c8f850e821edc18b8a91028d034e0758b3b01a603ac03e83a281a7034c07581590682070c5148a7082b303ac03e81218382248a07ec99b035a229a075c30d01d503ee8c3881681d72bc486f8c9901d503de0ff885681db409c0df81b5111903ae1868af1061a03a64af80d9836a277206ac9df13f606bc4cc40d381a6326406a80d91286265a06cc30d0ede03560698c99061a01f487040d3861a2cd2067c88f1305032e0d28758818b06943f640c38c2a068a05bc04b050d02d61628286815b3df44de409d813a24541598916814702bc3e8409d85720afc4db4093940e01f457f408f95f601f4501406f925a27da035cfb31f622afa034c59f14790196518807d13250186458807d1119016e516807d1319015646d807d1131012e4a2894a807b270c50382b713a100de22087f280071ec4001403189c2113a00ec8e91102192c7d98cc50005002663888ab1929000e27086688003007400a8cb9000201f4004800301e600c46b3803d006e3b747f18101075234ac1f380c2806f00540048cb9000600dc59e403d802a32e4001803d020a3b7201ec015040a380c65c80311ace07fc71a800920fe396c01b8d2b0d8a3bb420280608063005404e80088007007400a800100fa0024001907f1cb600c40fc804a8063000c00e80151972000403e8e3500ae00c476e80551dca0e544728015001241fc72d801d1972000403e8109007a34ac70183e3030a1bac6d38eaf0e6a0fec8a181671b3e096c16740558012005483f8e5b000201f4102804b9c06239401ec00100fa042453b8a6280630054001801d000201f408788e48007007400a8cb9000201f46b380031c6a07fc77280311dda00f476e839507f22b4c78a8ae0807b00540018e3503fe3b940fc8e0319723abc00e800100fa002401b804b1a56396c53180b102ce1a5c76a854907b21e6a018c015000638d40ff8ee503f2380c65c80311d5e359c02a80090b12158401e85c907ee119c72d809300963b741ca806f0dca1b9c37c870901b2476c591823704ea097c7778ec91b4e3a1c15289a8809700540048001006e34ac00e804a8007005465c8d6700aa016c77280651dda427403582410e363b7437686fd072a0fe4001806e80cb00546b3801d1972019476e80691cb6416408b824680d30e542ab8055002a00241198f33106a028c38d8d2b01a61bb4701803100dd019600a8d67003a000403e8c451886002401b8d2b152a02b41198e5b0166298c12383dd01621e6c4148adb0a921f3421981a523a6269c516405b802a32e46b38055040a3abc701803100d23b7402d8eed213a1c6c37681bc80b700546b38069188a310c00485890ab6016c72d80b30c5601943c082f30b91016e00a80691dba32e41028e030062002429f8055003a0004119804b1a561e4c1f38ed50722016c0374069802a081470180090a7e007465c8001188a310c01b806b1a563bb40258e5b01660f743cd404b80fa087c531401d803a005465c824503fe3b9404780b500963bb40348b3c809700247f6803d0096478205ac0150012023c83f8e5b003a07e470181ff1dca091405a8eed00d234ac10f88c0816b023c00a801d1d5e07fc7728245197200242c4907d1fda00f476e8f6d072a48c42d686411b3e15241d488f0811f005465c80091ace023c04ec0fd01ea3b7401b8d2a811f00546b38cb9003a07e4701803103fe3b94122808f1dda027472d85ef225e02d420880c4816b005465c8d6700aa002405a83bf07b23b548e98234813b08ec465408f802a359c00e81ff1dca) (q (ReplayFast.packedGroup 6 0x22612280c706a60c3c73b80b700fe0d3439f835b05320d9202ac17106a60d3c187803900260d6402a811f027a05142538089037a3c24287851d042e0d8a0dec7731ff207641038f9481130d6401c8055023e04f412280c7016e39dc16c828706a60c3c8ca8277059e26a40c387b9102210f414c8efa80ab0d641228353061e00e410c838b0b26015421c843d06ba05c427a81bd0026022415f807b1f46441416184590dc600a42bd913d07763d8a02ac35906a608641c58593048a031c73b80b707620d7c14c80dd0112015210cc245018e0d4c1878e77016e0d6c1af834d053208641b2d12b09be0e8405581b9102234c210cc171048a0c3c1a9835906b60d7c1a68299018e0d3c73b8039002602dc23b84830e7e01e410386e3043233dc143842504be137c1d080ab19cd08660b8803900261b8c8de85ef05c213542768457026a116401485530c8208641b1c1b703b10d361a6848b23dd0d7e1ac824500720d7609e901f01d90d6e1228353061e10f41a6848b1ebe47bc0764359848a0d4c18781230fb60cfc1a68f9b1ebe03b21a6d12b21de076219fc43d053235d2091c24506a60d3c1878123067e331c076816f1f360544848433f82e200e400982591b36143c28e85d9100206dc0ec91af07fd048e73b80b7048a031c1a9830f203e048c076816f1f3647bc79d912b17020a640ec83b0866f09dc1408d9c866b361c10f8cda862b0c546b5432b85de373218acd77044e3342177ce17044e33b212ec25d04d209d483b82211c71097642a82211b06097c6c041a9835214b426f41f597962f3426a41d39bb238341318de8837700e440f8abd202d03ee3ec8d6c81bb03ec06e841d08462c4a07dcb19083610a4587406b9c963af41138d1c805f01048c24025843e37ca009c013062a0094017801d0ff100be009831501f60096009802e8043126474a8d7c802701ac187817100d61494290802500260084289834f03ea254c289806b069e148412285ad016e07440e681bb0e5e0a1a0ddc0b70e5e07440e681d319ee0a7c189406b85de0cd40e881cd03a60d440dd806b065609bc12e8de080d701ac40441bb839a074c00a8e031d0e097c0dd422b86a208aa19ac7f7107200743f04333956a2aaa198caab026f04dc4df432d82e2074480740e1870a0384874401b803601dc0b7801782e2005c00c432b816e37cc0dd821d1c9505c60b8832d065505c60b8832d90160494434432b865601f4405432b8ff6007440c432990b602da193cde504fa3ac205bca6b016e269400e8a0e816f06944d240b5816a02da115d0bf045638641128dce845708741158e6686472b6c03e89e8863b45c451a431b998e0e8a18bc84d062b01f440440f181e2045a188c4f903550c3615882d1055d0c2e00e81b286072dbc5b44301935e2784194898a85fb433c5ee42e997ba432c5c341f1848a03b20c3c24503e204947b38186819f148c641822514d900c61228cc7024a033c07686db01da0ba44a3812500620ccc363865923c612cc20082fd03fa07e41a9816f024e211c7e384971f7e216c3af89870b3a1ed433342fd8bca17ac4e0403185d2251c248865f024a261c07585eb060600c40938cbb02de182c365820310010ba666382e885e73e5c42c42e9a0c2456417440a38cbe177c17683690b62031c05189ed0bce26ea176cf3711490ba60c384a7217606e447b42cf9c3a3c0c1168d40828f0cbc7588987056e051a166c0e90646051a165c329136505562739220804f0044013811f02a90aee29f8f1c85330a642da88fc8347068c15d42c9912a007446b42a592e20a9449142c783722622162c8a9024a240a0ebc2c50342075a162c8a3034a23f214cc42b1612109c58942578532095a161c57d23be022425786410916116c49b42b981960ae44fe42bf811247bc435816e854f15d48cf407980f225020d1c2a7115a0c940d142bb91b222f419188ce8573237452742ad8372292a153c32703450a5e23a915e84af2abc40a8aac83e3331c07641d7835a27e2068c88d112a2244454889d01a235a20dbcf6f1f9d068e4628329115d03160db80c5034506de4fd88a5035a26620c3c997035a228a076c93101d905ee0dc88b6828f051c17e89ca828f06943ce40ed81da06dc4ca413b86560ab2092c1b9024901ae0358014819b033452a4137803a06945104125848a069400e88b6819b1ac452b406b86021eea02ac4ab0f2d00760018c9904ad000e152800300fa2bf2001c1b900061ad434982a500fa46841618af8800706e4152825700fa0154152807d109a000c12b82a500fa04ec00e40038d260a9403e884d04ae000c16280cd0e8201aa066c2a500fa239c66382ba80d7095c3db82a504ae137403e86ab1f0a331c066831711c201ac15c81f11532030c55b4003854a095c03e800300ab1d04472400384ae000c0bd82a500fa01543db88e480ab04ec12b812509e605fc15284dd00fa01ac0a38613026e1f0446f805506fa231a0a3c07d09ba0a94279806b0c26095c0a3818706fa3fac4374187827604940a688df198645520a3cfeb11b501ae55f8ae315aa0ff45404003837201f4152829704ae000c00eca5911c9000e15282c703ae095c0a6807d052e000c58088eb15de05fc6618cc723aa2b0c0618a9f024a3dc400e400380060a9412b807d11c201ac3db88e880d7) (ReplayFast.packedGroup 6 0xd3c1a98011016e207c122807b006e11e4253819701d900de8b680370b5a163c17e407b82e2091400c803d09ce0d3c01c801309a2134c08e80cd0306028c1f680ed02aa129c09c8029246205c401c8013102601ec0a7906d165d028e0b8811d09ce004c22d8455009e40fc03c802880ab34e470a821f1cc50066508803d00720f9c018804714b6300400c403189ce1fa48208464803300f41f383d507c2139c1a99199003216249188f4b08ea11dc207912b0b89006601c803d07ce139c5088019208211940aa80470f960914060401982e200f41f0918f07ce139c220834f06a600448cc8a110072004c07284a50a5243cc27e903902ae00642638c6b1892315c5cb82f9031a0fe44d48a43006228fa00cc171008e139c009831f14ca3c3400c4011942200e4008919b0d5a015407280cb0742129405140cda05a123c0c78954814705c41a780390026091426f81b10146064404040a389be068415640118d5a015407280cb07ea1ab402a864101ca032c0518011019a08146b640cd8d5a015407285ad0b1e162c06580a302e2207c7c580390026037423b811905aa060407e401182e21ab402a80cd2332284401e803900260b6c008836f1e1204ec0a0401182e200f402a894d01ee1ab406680e50b5a16342c585890196028c50880b70072004c16882db0742251c097801102060fa40ad87e70c850046320901703f6004442b82588207040c11c8d730fc609dc6d5410399b2087c6bc40f782e21ab402a80cd0c8203942d6858f0b16032c0519199142200f401c80130742040c1b78947025e046416880f71e1209646c18d87002209dc80b8d6a82330d3c17c410382e23e2c01c801305aa0b6c0c0885d103e037423b80fd833e013c37180790279037664991af0281033623984830c8502ce0598e4904be38fa059c27704d638e202ac0b300aa04640ec84f70072284482080dd0d5a00f405b912b225e1dcc32c832f078611dc245847d0b1216b42a4819f1e120b6c2318727128e049409780fd066902ce06e811903b213dc01c8a1120821ab401e912b225e0b6423e8d6d0166139c10b40558232076406e9199019a06d4356912b225e015423e82b7020506d608c81d90072284482080dd0d5a44ac89787730cb20cbc1e18477091616242d68549033e3c242318947024a04bc07e8d7a833f00e417c8d6d097e06047a58145049a050208cc1d90d5a152c2d68589225d03360ec80391422410406e86ad1be203341a781191bde12fc26985890d4a16b423b848b22da25544a38a1d0786069407e4119977a076401c8a1120821ab48cc80cd069e37bc31584b1020611ac01c912b0ee610944928f091f35040e27b803d1f7e02cc281912b1e460f74062848721d503360f58353069e03346f28dc30b1e41fc16f87611e9a35240cc84b10c82063452940cd8b6e46641a9834f1be6379411c81710072004c1fa81030711032e0b891990b5a14842c4865480d30d441a780b700d2032c10e8a768197380c1118cee80d30d441a780b71a0a373c1149206808701a452a403d807a0914480403d807a03340fc804306a608143208203069e046405580b7061e0b6416f8811117e0aa47d3873f048a032c4a940cd80860d4c01e82050c82080c1a78119015602dc1878811030e254c06688bf1ece1cfc12280cb8196031489580690f4a297a066c0b7061e0464408818712a6010c1a98039007a08143208203015639dc0af81b5056a0f0c8998f5700d5010e0b8803d07f60a440078039002600442468043023202ac05b830f102222fc0c38953056a03341a99132819b05c401e83fb0522003c01c80130022123405b8119061e22fc408854f0d5a086406683a0823305c401e8e770072004c0cf86ad0232153c1fd8291001e0044021848d061e06f410cc17100260cbc90b913d036d06f66418080823304640558e77037a0b4409141bd861e04640cf86ad015600e401e8f971cee048c10182dd05b605bc6418081124613dc8f18fcf225e11ac8bf8477125e118c4a3812512ce1d6c4ba411982e2067c356803d0072004c3448f0b0a1e046418781d9065e478c32c8fcf225e3c2423b81bd05f2080c7df873f0f95085e4238fbe837b013425f818105e60512091c123037a39d41368eba837b048c13c82611d31067e055803d1cee0d4c75e830f033e36d413c82611e063a6c1a182db163e091479c8cbb01d9067e01c83fb0d121f74781850f1e02190413186331d363c240c381b313f5033600e819f0199048e6d98d8f04c6367207ec45113a5037601c8256807b00f4055c0390661028e01c833281133dec305408192f625c202ad1e312a500f61a9830f1cee00e405b8245018e015404080890156037421c803d02461f6a01ec353009e28ec0b8804f09ea09141a9834f061e00e400980b701fa03b40a0902d02fe331c7ae830b0882100c81585770af63c7c26a845907160b3c16c80a3007a0a1a07ec0b71ece04e406289470c1617a416740dd81560ec407e80dd06fe0db43058801028212ac01740ab887a0a641d8408180aa09140208081042d02261a98039061e091402a8089037a076411f800d015610f42e1857d21a502ae1878e7706a609140638055011206f40ec80b7015603f4027821782460cfa0dec46b01d902ae0ec84df07421e6405582991a2a34c463a8167117d)))) (q (q (ReplayFast.packedGroup 6 0x383c6d782691d2109be7078efd050236ba133c2811b2508fe09d894300f628e420f8a4080bb099c02e823f069e0d4c0768f9b1f9e000a133c23f00ba06aa11fc24500ba1cf20ccca271316030c51b405d80ba08fc06380ab007205fc123834f06a63d747af830f033211ac23c8a5b0c8e01241b8860b03b2200211fc23f04ce01760848245205a0cec02e4267840e2db211fc20702de407211ece451d72089c68b41d78a560a3204ec09d123226e415a89c482f305e41ba41c3840600020dac54b0de5067e0c78194830313e453981cd0052067c02883ec802b0054621417b843e326a09bc14722d20c8a069c137125e0a940694137a0c601ea090c6930007000c02e812103ae265a090c05d1ece0b9a001c05d0006075c02e400380f6000c0bd405d80ba277418e805d13ba000c03d405d838629c403d807d062e06bc4cb805d13e606d4090405d80fa070c11e807b026e06bc4cb826714e21ae40e089230e8226d43db805c826f070c538813700f601f418b81c1124606041d1423d80fa0c6c03d413780f601f40e0892300f601f413781af132e331c03e81c300f606bc4cb8a01026e099c35c8a71062e254c4da823d0f7e1e1c24a823e84df070c03d8a7100fa07040d789231452265a133cafd00fa281212bcfc7039e211c2738f0c849b042481641ad84862d240b981ad034a05ca121c17303af09140eb417382e6090c1268a4b146a05ee122817a849b00747b38b48848705cc4ee8f67132d05ce03e8173140a32644cb423f836a27ca0b9c69300fa0d0440489970386228c36884ad02e508f630b807d09b21d044f741c380fa070c4fc422b82223e3a06dc0bf01b502ce0598dc11b9a098c6e14229843e006210ec25d04c20c5205dc0bb12ed06de2ca80d082e305c40db419182e20642011c171004507ee0b888c8837b05c43e941bb82e2286a0dac17114b105ce0b88172833f05c4476414982e205220c7c1710f4506060b88d0a82b705c457a415782e219aa0a7c1710dc5036e0b880da829b05c40ab414b82e2400a08bc1710f2903c60b88ca681cf05c47b740d982e23c7a068c1710a4d00a60b8802880d302dc1a9806394ea465411080d880bb27944fc8a01140a27bc26b870306f9010e35680d080831a04008403b82e2044405f80e680630c3c008400d801a010433d8673091611e4321803b0062338c03186a5126a3f4c3e482d100ba010c7a48208808705c424585dd04b6004c54b855b041100c6006867b0ce6121423f825b071620046f982db05b23c24725846f016e1c9c01840418206003201dc00d0206122c23c800d0cf6190c01d88010f923f3c671403b82e2003412d848b08f219ec321804b029a1a14339803b00260174020838b0bba338c49a80630b1208242ad82ba8083096c025814d00ba053c2428f0905b647c423783cd076e0ecc1ea80f08077096c2458479001a00ec321804b029a06aa01dc67b0205003612d826504ce3c24021804f030200340a6814108f23a5c7a584e70b5500360218267001a01a40d5818f0302013c020804704b60994784851d0a2e143c24280b70b5e28444eb90d3036a4534361803b21ae045a01dc4eb0356096c1338265079a043c8f881ff05d60b940ad803b068a0c74180403b829600ea0adc25b02b6067c301818d047a0c6450b41b5891211e47ce419f9a92356c13e8d58831f0604133825b04ca063c78440698302099c12d82651e1201a40c7c6dd142101a61338043008e003c12d82651e121474356818f043601a20c7c26704b6010c0238479009e0994784818114223a5c33c8141128e053432d8fe10d921ab4093824305ea13441f68417048a031478b807a8303099c021825b04ca011c1948f09001e3cba0adc14b1d41010e12d826704ca047c09e826704b60994784811f0302010c23c81451d2e05542d54147945e01f44c7404382e206040cf825b0026099c1328f090cb6056c08f814f0052063c27384791d2e12ec60c814d0916122440880430d5a46bc0f180d1a2560762021c1711832096c009826704ca047c0148f090cb6034404c82f5028e437402180b6835b06bc4ee4147845602da068c26704b609947848c19023e0ca4171832d016e010c0d281af035a20f40a3869d082a09140684147865202dc02181af107a06b40d282e30d8e091406282cd05da051a0cfc17104b6004c1338265023e053c4238028830305c412d801304ce099408f814f00523c2432d815b03021bfc0c7c171090a11fc26a8af5014a0ca20c0c26704b60994784865b02b6121423f862904ce096c132846f1e11056e0b8801305ca1b8c0a7897882970c9c139826f1c0d04ee5488af08233020c0ba814b02a2366a081c01103d5037606e8c3481fb03dc5de8c2f04d6302a07bc0f710862f5a07bc25f04ee306a072cc3517ba097c61040dd97ba09dc63740cb895a1912051d023198e09644d140198032346c1358d068033097c13b8d0c802300440dd82e68023284401c801923360d4c00880ab07162004784818700f706cc4fc40379c3a087c6a04031843e347200cc3530022284401e80b7007211042738019006e44d401885ad09fa3e5c2c782fd0c5201ec3cf82db0fb6032c24586471492028a065c2db1e760d4c3ed803902fe1c8a051c039094101ee01c8f9706a6129c2298801094100de00c803d09ce) (q (ReplayFast.packedGroup 6 0x255c139812504fe04ac4ba427f975a18cc5d3427395820af44b140158302132c220847b08fa11fc25c8471002a3e5c3a78035037e07e43478c2b182e1ca4157827f17d1005600a8c23016e06047cb822f037e080c2218b72802b132c25c859d0d1e060423e847f016e3e5c3a781bf040607e422182af04e608bc00a81a30da509ce5c18b7116f609cc5b5427f85422b42139c2a10c662b420c5cb7d1876062c5d4425596ea19945c141e5816e132c25c868f03ca095406b873904e608bc5c14255888222ec4fb89d90b3e0bfc61d41e5899612e4347844103ca09cc4a38255117509ce06b8739045e2d942258b7684ab110403e80b115da0c145ba41e5975a2e0c0c58c4083c307845d68271185d0786139827f173d061e5d48c6304da305a0c0c20508f611c410183aa81bf133426584c908fe12e4045819d086a330c0ca80df030106164a3895b00fa247a028c511088a111c0f2804900a201340f08255060e0c5c5d68b61185e2e0c0b08185122a098460d8921030e096218bc441128e0c5c2ff844b02c609e45bb818512290c5e23e847116ca2e7c5a180ff02ce068c1228205175e18fc3808886860f1104222847d08e246ac30686c90603081432342558a22095426684c108f611f423f847100562d6a12ac471060d0256266847f0356022c0ca8255223602547e3414b940e274415e89268033052c00c8ce085eb2f6c5ee84d485db12c41758e1d0c6a384a175c6330c62385200bcdd11776005a15cc24505710b3639f80ec859716c40f9800281ef03dc0d541b38a8e41042ea87270b5503a607481b3132a0b2c4ff42c78ef61052066c5ef08da165c06642c39d52089c6874243872624ec01992188347091412140e9830e03a416680eb03460c9416342c181c614741de41db88fe11ec22381da8487090c1ff4241848234dc68b86311a710906120862f16050ace01f804702dd0846108800f202d0a663618fe916ae14ec2e080f083a3195c16140a380fa29f2013c33b0145007e00f802682671ab409941a78582069a0acc341053101a6034832881c307440ac407780ee0382100c81d01550526009814883b7019c014416d899613240b6870d187106de60b82611751069e03e82b3139d064659f8b4109a905b662d8c5909a904be09788cd15cd05662ad81b6828f187c06540f985820adc07c410185da09ea07dc257018d03e655d801d138903de471801d112d03d612d819d198e0c2c04e409f82da091412d8013032203dc2f382b8802f005c15f8ddf103635b412d8013013e0d3c1a9838b0c6203d407b830f1bbe206c1a9838b0c620bac6ed866112fa069c59840f7848a05b40c880c481eb206c1a9834f1baa1c4c32082010fea36e204fcd6d002e096c123810d0106027c0a9883e813f005c07c8246811b2bcc00e89de802f0afc04f81d3002e02346438ddf10360d4c1c5810502ce18c427d8883240623fa046c017057e027c0e98c87016e35b440d825b03d6194c07a84eb011a095c67b85ef07e103d6063814b020220b445140179036005c01e80b703d6194c15f809f03a635b407b83011bb603ec33e827b01ea33da07dc81b03d6194c6b6825b07160bcc1a584fb02960f1456d4017848a0afc04f81d3190e02dc6b680f71036096c00981eb09d6194c07a808d1bb633dc07d8863002e053a07dc59d19ee04240ac8d471bae059c8f440f5903607ac32980f70631027e0a3825b1ada02dc17a809f057e321c6a3814b01ea206c07d82eb03d633dc1a7835305c206a41c540fb990e351c0a580f5048e206c12d8353209e0e2c0ed920301f5051e12d881b1ada02dc17a814706360c5c67b431b81ee206c18d824503d50c6e27582e106330b4c0bcc2df02f10c5e175830f0119051e12d881b1ada02dc17a814b013e0afc18b803d05a640b46ea905d028e0d14058898a86030c0440d4317903633dc180c03d01190bd60898fc7018e211c3e583db02a9027e15f8c87016e0afc17a90e7013e206c6b6810f1f8e052c1238353061e44bc1c580ff09bd0bd66b6825b021e0bd46ee830110c63ff2180c0b31036052c67b82eb0cf602341c5834f209e375411c869501fe233a17ac10f080a47ac2624075803a01d215fc0b701830afc431881b1ada097c13b825b0026296c17a834f029a0914060839f018e03b442380b309ce488411083e71d310bd613b825f103635b415f886314b6355c07b825b03d6194c04687df04420bcc71f867d01320b7c449905907a608ac26a83cf1d3a3a34651842d1d1d0bce3438f8905db13a445042bf84be09dc07b881b029608a41168e3f1d320bac2c786730d0a0dd2132c26504ee097c60e426597b2098c5dd414b80320afa046c26501fa0bac33d838b05da052c001853f04ca19cc33d825b00263d5465e80d1011a16247f4414b8d0a19ec12d80130c5a338c27b893d1eaa052c1a4858905aa1de2176c26505d619ec1c582ed1ce618d4318825f1c250bb613282eb0cf61904046c2650cf60e2c67184f70d0a03f4046829913be268c85442eb84ca07ac008826485cb30c41358bbe85c7366c4d49204859f053c21242c389ee16447f342bf99be098c67642bb871602aa156cd6d0155008605586810cf60082152cdcf1b120a04735429980f61b040c9426787ba1e82010c0211bc2099c74f428d9de638241408dac84fb) (ReplayFast.packedGroup 6 0x1c5a048c2d305b205e2043c4ad054d00de01b8e6a808b04ec1c8804480e31734352858901cd019e0b7808a80bf04844754059824222a2028c1211205010e70d8e69043e34fa005cdc9044e339a004c287047a002c1018008801700b4143800b0086089c0fc8e1e808707e4678400b805a014401983570a56071c2ab805704a2010c90d805919f208942c28231041a343c68880ab05a2002c6834059805a01441c9803503ad01461438051044e08bc721806f1c8101461438d1319f201bc11282c280871c743b4839303ad00b61438e471a32072411180911d5202ac101806f00123ad41c9802d06ae14bc0218ebb07f607e46ce8e2700ae014438a80a90e9204a408a405180ae155c0e4921b176e0a7410783431cea002e124824b0015010e1118ea900de3ad4297839304463aa40558357039207e47138557006a15bc2f485e1022a1d1c2828509041e2eda01ac3930efe1e143a486ed127602bc5ce401590f2005443d81a5110500760d18354802b220c00e88788003110400a89470406144400084cd08fe010c1848034808700040248441088e050c1448042806b000405b8049006a005402e8511088206141cf80ce8003133423f847108f611f4260800108820a1401a8015099212e41f988bb00a210f40158195170214440ce40518d362ddc5be83c116f100d60288035173e080c5a781610406446c00a84410309014610180352236005422080511686058c0c24051806a080c88d80150882059c0c2403580a2080c00a844100020a1423e847f08e2450c1fd820503f2096c1448645055e1b4c32f805900be00d45f3880d182900d623e847f055e00542208001050a00d43198c1b18a22fac1c982a1158d017e6128b4f181630bc61485d30a72169408a4059802a110423e847107f60814322894913e9014600a844108fa11fc02c805f19c60144619914307f608140fc828918da317c5f682af183e18cc1508acc80bf11f4238830080a3080c88d805900a2070c00a844119c630cc5d7805f068e256a02cc051002a1104265847f097211c422481b50d16091c4a483fb241a276448989f080a3080c2a58050802b00542a5820300b2014601c805103cd017e619816516c5016600a820300b2446c266847f00ce017c83f8195033a133423f801500ce017c83f81950406016488d81f080cf080c02c911b099a11fc0248a5b032a407202fc059002a02dc2a5844100020a1426684cb088a11f4238800505ee017c675828b0c1a19d4180405f81ae088c5bb808716c9016602682030882111c288813e802b1104223805900ce01642208001050a132425c809301be0a2c00a809308820004142805901be0a2c06b8071039a012405b8225000a07e404c820303b6042402f40df88820004142809301be0164675854f088a183422382590c0a000a06fc0d703c20cc2049c059088a111c23e847f00720b4412c81f90561021e2258b8280e301642208001050a1114223847d08fe30ac03887390516096404381f90619021e5d48c3b04e20cc2038c441088e019e0268289028901660388c2b182e016405581b704c60fec631405980e2305c615844100020a1462784c90972019c1f9847d08fe30ec043800503f20abc5f482a100b2062c4e489c680b307e45f480df18560a8405b81cb088200041428c4f06ae0fec04985390ba6093c39685330e320ebc02c85810e762e4a06fc4450ab2155c6308c590a8a038202ccbe900b207ba043c4cd0996082a038c1f90882111c23f8471025601341018087007201c2043c0b7040604ac23e847f055e132425c844100020a1403383f3099a132c04380df024a0fec150868f025a08bc61b8c4116a20f1c1318ac515962a4c1c981bf02d904b62208001050a2ddc12a8acb06c22b22095c203099212e42208001050a019c1f980b7223611f423f82af08820004142812b015608140a58c2516e62d3c5cf8c29078e0e4c09689648297052c15a819103022dc20c8c26105422e6a0c0c44100020a146088b4d182a0f1c1c98964829711040008285029606040968261129e30420c0c44100020a145d18ba716860f1c1c98ac482971104000828516ee2d94096894e8257446c23e847f055e133426584c90972021c06f8125054204ac3f5822f16ca05940c8412b88820004142891712a2253c0588b76824b2dcc1178c2281bf303c1178b70810f2f841178b6a80cf073426684cb0092010c101805d05ee07e404c8a5b03b5010e02481cd099a132c223847b08fe073c17b81f9013200a41018a5b00cd00d65a7863316c100561f981e480030604220829b0002081404382468003060405b8f970072005432f84410aa2111423d847d08e200d410182050346110c87780010086181c049866518cd024e5c1822f18c5005600a818100df00e47cb4015840a11ec238801504060eb200ac015088206042a8844508fa11fc238839d00de183c30382950c8e24dc049406f8882060414d839d07b2132c23f8f8300de0a5478d80938302110414d81a301bd01be7cb8180802b0054037818104a63e5a037c205002a45fc1448181088211ec23e847f08e21914590809300de30bc6148125006a068c6158f2d18650496220818101be0a6a043c47b08e210d4043409383021104265847b097211c401a868e80df11040a5806f0256024c0928b308257))) (q (q (ReplayFast.packedGroup 6 0x19dc0148109205a067404f805d238e0f4c013402d802e088405581d50cee02cc00f83530cfa19dc014809905a6033482c8a231ff6024c0ce401f8cf6075433b80ab003e0b6408f401f8cf6075433b8017045a02ac00f802d06a619b433e867700520b4c0668091033a13dc049c09f0da1007e5b8826b1705005e33d866d0cfa19dc055801f002e024c16c8bd5021e0242049c0ab002e024c00f867b0cee047e0568277050d043e631826b182d027605580cb05a20b4c016ccf704d602b200bc01f06a600b400b80ca805b19ec00f8353007200b43b1819d061602746f6402d803e00b400bc2d1002d02361a986770052027c046402d81060d4c7c2801f023e19ec04983131b9600a47088c8d22e6028c11b8d4d021e002c506802c8147028c4c2411f803e0b6400b40cb83563e14045409f81061cfc0654093803e19ec33b8093013e02ac70b8d7704f237b204fc67b0156024c19b809e823300e4009808b033a0b4406d409f8cee19ec05580931b6609d475d4093803e0d4c33d866d0cfa19dc014809f002f02ac33d867717aa024c15f80171c2d027e02381cf00722184013872105b60b4422a8f8507a6311c0d5848118b6296c9158111172a31541d68b5d031a00b61ca805a804f00e443092210e41007e1a9866d0cfa080c000801f05a60b7c06685ef012206743f3910a803f0d4c08f81f90406046404f80390cf619dc00980290d5a00b407c8feb04661cfc093919d009a046c0a480cb003e24a428786d1004e02a208fc353048d04661a9866d0cfa046404a8f3f035613e478641198cee00e433d8353013e0464802850f009219b433e80ab023e04ac06487ff0ec6067412c84f9030e3c32019c0330726015c640921a82570124041911b16fe460208fc0490072004c05e811f0e79046601c811b02323f1a08fc18f0259046601c811b14ce0efc7cb81191d763bd407c80f302be020c34b8cc8823300e4024811b0292047c7cb80ab02323ad41318e8a82371f2c11988468233012401c8a6702920efc08d811f023204ac0ce812d9eca000a095c0f302be020c34b8ca882330efc07980ab04c603e40af80830d2e328207cc0390ec6067402591f50005027e33b867b005203e433b867b00523bfc0558039233a143c75c8263013e3a4a07cceff015636c413c8eb8811b023403e812c811b438464c86d080770c840468cc701f1008e0118473090a3f940ce4023807602dc0f586710d061a042a08029007204ac09f820719c6246c65e893d016a12ac08c81350b9a1b5c16a836b0045046614380ab0072046410e8cf6826b00e40a38135027205220a3c6710d061a0401c80130c1a40944b4817108660b54011413f83d619c434180390a8203dc048412b83d619c434180390a8203dc048803b01c307ac33886830d0215040148039022604446718cbd127a06740098feb00360acc0a78022807702dc0f586710d061a0401c854101ee00a400980d1014a038408881ff16aa06748b9812714ce011c0a4873f037a007c01d40a583063c3426a80a500c503de220919081c3024403140d1815603946348bdd05b21ff2047c9430d82023a017cfab12d2110430640238296034427b8013005e0e9c8de859314263eac01140d189ee1224243847b06fe452449a40cf8072047c16890850d4901d603d807513b902b619580cf043e08b4732405f80b201f402f407788fa024201dc0a900c900a601d80290bae07b2014c14703461b4c01d803900ee034407b8f090a2e047c0a381a3015a1b442bf8039029603840ff802881ef034403b867b0076051c10281a3007202dc16c82d10da203dc524819c81ef326412680b481a3068c1234077828e068c368867d007602b427b86270672156c068403b816e02ac03b8677040a0544059812901fa35b4336867d0cf6051c0d186ad0072004c36889a3033a091c10381ff027e00ec04982870442044c431827b01ee37a478c81fb047d00ee0ce80ab1ada049c01d84a702550546055820500ee19dc09480fd0cda19f4048414b8956128c0a040d183fe03420a3c1a303d604f6361800281ef00e400980ab10c6056a01dc0ab016604a407e8039002603d400b80c105de06ac01d810080ef068c0f54029a24e0dfc2198013005e04f403b802880c301844a180f68287069c4ef82b7138904fe0a88d95055d04ee75b8d9904da39ba06bc0d708d104a61328128825b45bc0b940a9815645cc054807d033104ae055807b12a6064c461892882530b9460641158072211c00988a100763f1a056c1ad0346150c2a08545007204540568125028207ac838833b0da104963e480aa815b045405681a3007215e4368833d009502b601c81150346150429f85450a1e143405580b703d605fc33680ad1ada0be43e5821a815b00e416c80ad050e04244298cc704b104560d1819c81a300e4009849f061a034423f84b481c33d54168843e81bf0e8436383c2802f09dc131801681af035c68682611a35035e13c826d1a0d02be26a82f505022eba005c821015e08b400540358726155c01a856e813f3c2408f82d10fba013412d828f028a051c11984a703d6027c7fc40cf9a06088469d40af99ce34c41108cfe815345cc055808f00ca266446189888127194c0558039185a30ac6f686770cfa3aec19b826b1cea0b6408f82db050e0f4c080904d02aa) (ReplayFast.packedGroup 6 0x80c02a8041000a02ac01c8087007e04440f5822b018e03440c1865301363b8c275825705ea09d45d7403f8406010400280ab00ee080c02a8069020e00fc02081eb013a1a04342808503d2009a034c055008202341888068811b080c020800500ee02aa043c20300aa01040078005015630d47258df304423af4088806900ef08ec4004069807207ac33980fa80ab080c02a80051a3a010400780ab19de09dc6a0823b00ed010602a800f000a02ac0438d1d040633bc034827700823502043c203010e044401f8005015600e4115808901ba20041c582dd01f5022600280b70072004c1a7802d01da025c04d8853015602248de884708b20234072820109aa1964074408d800a0b7406880a48113002c00280ab00721f6c6cd830f0111021e16583e907ce0104013c00501562004013838a80ab015405b4037801e001401b405580aa091c00280a70406003c018806280ab081c0438203014e003c00280b7043e018c02a8031000a04346a781fd1b7e155c079917315b1021e0078005010e399c10180311b9e02ac11d8e6b04ee392a043c203001e029c2ce800500ef018c05b406d80721a0409881b2801f003c05b404d800a02ac63782f505022ec2007c00f00da08ec026406d8062003e00280ab00720b6416982df05c2003c0268087011a0c3c07e8d6d071604a403680fb0176006435385031f7e0ae40628091108e1aec22b84e5052501b600782450099003e169800500da0a440078fbf0b9a000a036c5ef019a0b8416f82d305b200e400980d70d0601cc3f3807700da0264806822b0a1a145428e902501ee06ec81c84f9090a03241cf83eb08b6042a03bc2e105a6001427b80770d4901b616980cd01ae01cc34185ef05c20b7c16c80ab0072036c4368091204a086c423806d01b216cc190812e81b70b4c002807319c60ba206ccb65175208b45cc406d800a02ac8a2806d0149035e0f580cd85c20b4c0028039061e000c59286a70a5a08647df860b0a9a139401e401183e6004205dc3cb073606e40d081b113023e9c05d408d809a080c046816f05cd023601c804d1f2e3c2c01e80290435021e02682d305be002c0028f8b032e07c2026c2d300e607ac0438039009a0b8400282111f11021e02680390422013405b81eb00723e5c0ea82e105b20b4c00280ab0d0e13a4066808d0246080c0fc816f0552012c043813b078e0852046c04d03d600e404640cd809a3f6c02681eb05b200e405580d7011b3c2c08d821a810f02ac17d807d016222ec1418ade809b021c16c804c810f021c04682d9015635b417082d3000a00e40f18ce302663f3c23b80ef042d023616980390026001467181330b2a05c2043c2d300e7001490b800280db00140558c1f17b609a45d74065929201944f881af13b1013e67780ff191d013600282ba8017002c0028a49243d002e00284ad0016191c30d8002801701340058103000a021c2568039002615f4103857902ba03640278cc1048a0d3c0b4803d00f23e94178829705c6121407d81c507de465c17c843b097631ec163404f809a002c0f5404d800a29bc320400b895a00e400980050bf61a0c3408671022a013c268811d0c9205141f9804d13b601cc005806d086d01ce3418681009e13442fd84ad0ce2045401c811d0c920fcc00289db002605f4036c2990005002e26384cd016e0244005404f8d0617ec2568671022a1a0400280870072004c078806d076a0fcc0ae804f23be46f4887406d8d0617ec2568671022a00e42fc8681000a021c00980f10156276c0398205040e023421b817d000601b40fa852d03a20b44609825f184d023627a83b90a221352036c0390b3201b2039c00513b61a0c2fd84ad0ce204542fc8681010e00e400980f10c8e11f424184d50b320ee421b817d00db02dc8ce800a806b1a141a4402d9ffa0532015c28922f100a63e58155108d00160d18004803f14bc01a400583d6001405b4017872601ca002c06d005a007c00b83530cee00a40558039011a11c423f847d08f61304266800100562d9c5e781951712089c0ce800505b20b4c43f8bc5237a05ac0c6804f168a0eac5e4839300b5027e032894322ed023633e808d05a6033401683530cee00a406d809f0339036e1a9808d0cda19f48e38090811b04f403683530cf600a401c808d0ec6012c004408d811a00b2036c02d06a601b4024810900ba023404e4095998e00e400982d10bb6096481680db01360b02036c02d003e0d4c336867d0cee00a40848111022601b4168902d16aa0b6c01c81cf004e21841e9845517162f1c0c6809480db00b408981110212007c1a9866d0cfa19dc01c8013015601b40e78047013a1aac0ad801b02523c640e9814f0202284c11f409d8072004c0ce91ad0f96067a04ac48117a22d1c1d6805b072a2f32036c677055900b601683530cda032c16a8095018e01b40d5808b142640cc512402d813a0d4c10180290cf6019c0268039002602ac08d81ab011600b4663818f00120c2c1788142813b0d4c0168677002e027411383530156024c059409d86a619dc05580cb05a20062049c2d1019500b616980ca803f19dc33d8353002e007c33e866d005a075404e402d844200b416c800500ba0c44532402d805a02647e3805c805b08840ea80b30155007e00b8221003e00b416c800506a60b4416d866d0cfa)) (q (ReplayFast.packedGroup 6 0x3c0038017050e0c0c00a8005015600e448d81ab0106006c006873f019e3cd449a8cf705aa3eb41318209015a15040118cbd153a1a0c893802e802f005c00c801f8026067200cc0130002002c671800508d600143b980150cb213dc00580070072003407d82f30222006c39f89351f5a04440098001001e0384104400d80263fac049800c802b07ac009c30f069e000400780390026001400a800b03b244ac32c84771f361cfc03c80cf00fe0b3a00ac001069e0c3c06f8245000e003c01c8015001a1f2c7e38313050e33dc0768011053e331c16440158002001416e81a90023000400280ed036211ac040400d800e003c055825d00ba0c54143826119ed001e01881eb0002004467184f7000e1a1434080390156246c0a1804b001a0054168833b018247bc002800119c6056449e82ed2151005634080ab001a1a1433980390026001479a807108ee14fc2a485a91d2e06240d58083041205d443290428023001c055800b01e9001e00186730d0200e40098005002219047f48cbd000e16247a485c902ae284c16d81dc8023091c00284f70ce61a040078039002602ac00885a90b4e039c352801500320b44059401981560b4407e92350451005600286730022169c01c80130b52039c35186a5000213dc3428681001e02ac5de891b08d60b5416887c9246a00340ce8267055618a400c9149010637a46f3814b008a077a008c005000213dc3428681015600e42858011002a2ef448d846b05aa1f240ce8035010629842d782090a9207dc9108864802b003c055812505a208d411480b28023142c002800102b21a14340800f0b9a3cd42c485c91e921e4c23b848b0a9245b41d2801115f2084c10f8241021204440cd80b880230bb45348de680132bcc005895c800302dc0078005015600e400881eb002a00a400080170012007c340914305fa00dc1c5827705b60b445ed8cef006a01cc53082eb01aa01f40588ade803f0004014801103d6194c01f800f0072001403183fb03f21a1c27481410056200c00881eb0ca600140008029001e018c1fd868709d243b400480170156050c0d3806522e618e40618a26802f001400f4009801e001401c806b1a3a392c8a18024800300a4008800f000a00e401082d100e600040048f85198e012c03540098022005a000c01100420b44000902d002d000600881eb00420b6c34086850ca600e40048027202e000486c84d48013002400881eb002a1a042c68609014240ec0719067002200841688029001e0014055828d054a010c8b982390145008600a801103d600fc01680210a9600042d7816f033a13e40bf8034805b0014014800f002207ac01f816f01f201aa014c05d0052005443b801103d6194c0078039002600140e78047020222847ab814f096e130c6048c69104e088417a4029802a00440f58005015600e481a86810052037411a4029805200440f58039206a008416880730d021a1422e80150ffe0024055809522e6027c2f48639133100a600881eb0ca600e481a86850d02008416d80270b1a11741bd80ab000a010400a87ff001200fc77c811314c209bc04a83a9072245cc02d4027800a02ac02684d5015e31b200ac009004e02f405f801103d6194c01f8039000a02ac00a87ad021200a43ed8127029202747d181530016027c0548773000500a605e80bf03d613ac3298039002604640ad816f022e218200ac4eb000a00e434390350029009e00881eb0ca6003c00280ab004e018c34080290716033c0014029804e00440f58005001e018c34080370fe202aa013c011007e001400f802707f62d52013c0050022007c0f584eb0072194c3439143002d007e2358002802f00fc5aa401587ce009a008c245001302dc00a8029001200f4007800500c600440164015807a04840288059061603aa004c03d005200fc002800918ee347400a816700de08141fd8d2f1a72090400b401582de00540b39132801302dc00f80090206013a004c01f007a014c01e8029016e07ac1a7820500de003c00281f90206002477b8f011de238dc1518032803f02dc102806f007a00a401f800f000a02ac024804f03f2014c71b80091dee3c0401982b7003d014e037800f000a02dc1138e5f040a398c8c987510dde0e4c0fc8b9d1c45013e01f800f000a326c1138cca8093048401c914300ce413c162403d807e003c00280ab0072012401e80ff193602dc1138ccb228632140818cab0d0209e4666403d809200a400280ab007a0c3c04581ab0016014c66381431a3900f60148005040a34e40378d2f007e31dc0f58d1d02ce07e467a803d00ae0efc1214049805200fc0078005009e02dc0318049020600a400280ab0d02350413b8d1c809300fc007800501fe05ea016c00500be11ac03040298052012401680050072031c0d580cb09f211ac0bf82d700be03ec16b82d1007e003c00280ab223648d44d0827d020a02dc64d8c8f0442332a024c00500721eb481a81eb018e194c7c44041807e00140558c8f190a0a046664029818e00b401f803900821eb47cb8f3f005205ba020c0c710a600b4005803f000a02ac01c8041008e3f1c826809b012e129c2738ff902ee12148f8838b00da0222020c02d007e05ba016c0390116214c38b80ed005a0014055803910021f6c16d8f391b3500b601c801300920d3c016403f816e) (ReplayFast.packedGroup 3 0x403d807d1286265c001800508d5000603a8001065e000a000c001003900160d781c102e6034a000c009048a0024000800704060014895846b059900060048001061e0764004830f0002002c12283a10022137a004c003000e196401c8203000a11ac004914316a900260ce800b001a27740af8007016e07ac01c8205040600140b7800907f60bcc1208f89016204da006c00100fa023c06a4009946e06940044007816e001c00b801300320054006800f000a00e40018f4123ea02d200cc00b002600340078007002e0a1c00080ab193200ea006c013003e002c0008ce30cb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26072 : (runProg 6 (evenMask 217) (s26072,get4 s26072 0) p26072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h78 h84 h86 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4166 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2021,Z6436,Z2021,Z2021⟩,⟨Z2988,Z7459,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z183 84),Z4745,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1327,(R Z5548 u87 87),Z1327,Z1327⟩,⟨(R u107 Z2235 107),Z6758,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3202,Z7700,Z3202,Z3202⟩⟩,⟨⟨Z366,(R Z4896 u112 112),Z366,Z366⟩,⟨Z1536,Z5787,Z1536,Z1536⟩,⟨(R u49 Z2495 49),Z6967,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3417,Z7845,Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5056,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1818 107),Z6090,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,Z7216,Z2681,Z2681⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4244,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,(R (R Z5243 u56 56) u120 120),Z1102,Z1102⟩,⟨Z2056,Z6532,Z2056,Z2056⟩,⟨(R u107 Z3037 107),Z7492,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4763 u78 78) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,Z5622,Z1362,Z1362⟩,⟨(R u43 Z2252 43),Z6835,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3255,(R Z7733 u92 92),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4916 u78 78) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1582,(R Z5855 u112 112),Z1582,Z1582⟩,⟨(R u113 Z2517 113),Z7002,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3519⟩,⟨⟨(R u16 Z779 16),(R (R Z5094 u78 78) u86 86),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1879,Z6198,Z1879,Z1879⟩,⟨(R Z2755 u56 56),(R Z7256 u92 92),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4556,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R (R Z5294 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6594,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3100 u92 92),(R Z7588 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4809 u56 56) u86 86) u120 120),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1426,Z5670,Z1426,Z1426⟩,⟨(R u109 Z2318 109),Z6870,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3283,Z7770,Z3283,Z3283⟩⟩,⟨⟨(R Z508 u78 78),(R Z4965 u86 86),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1625,Z5956,Z1625,Z1625⟩,⟨(R u113 Z2550 113),Z7036,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3614⟩,⟨⟨(R u16 Z796 16),(R Z5124 u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1955,Z6314,Z1955,Z1955⟩,⟨Z2827,Z7412,Z2827,Z2827⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4654 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1310,(R Z5441 u86 86),Z1310,Z1310⟩,⟨Z2204,Z6690,Z2204,Z2204⟩,⟨Z3169,Z7619,Z3169,Z3169⟩⟩,⟨⟨Z333,Z4862,Z333,Z333⟩,⟨(R u93 Z1501 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2335 45),(R Z6936 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,Z7788,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z576 16),Z5018,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1742,Z6022,Z1742,Z1742⟩,⟨(R u113 Z2614 113),Z7140,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3712⟩,⟨⟨(R u84 Z923 84),(R Z5156 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1985,Z6366,Z1985,Z1985⟩,⟨Z2950,Z7443,Z2950,Z2950⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z5191 u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2038,Z6448,Z2038,Z2038⟩,⟨Z2994,Z7467,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z187 84),Z4749,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1341,(R (R (R (R Z5577 u56 56) u87 87) u112 112) u120 120),Z1341,Z1341⟩,⟨(R u107 Z2239 107),(R Z6783 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3206,Z7711,Z3206,Z3206⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4900 u56 56) u120 120),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1541 u29 29),(R (R (R Z5807 u56 56) u112 112) u120 120),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u49 Z2505 49),Z6983,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩,⟨⟨(R u16 Z685 16),(R Z5061 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1840,Z6110,Z1840,Z1840⟩,⟨(R u113 Z2708 113),Z7226,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4356 u56 56) u86 86) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R (R Z5254 u56 56) u120 120),Z1112,Z1112⟩,⟨Z2064,(R Z6550 u92 92),Z2064,Z2064⟩,⟨(R u107 Z3045 107),Z7531,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z251,(R Z4767 u78 78),Z251,Z251⟩,⟨(R Z1407 u92 92),(R (R Z5639 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2276 107),(R Z6844 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3262,(R Z7737 u92 92),Z3262,Z3262⟩⟩,⟨⟨Z469,Z4924,Z469,Z469⟩,⟨Z1592,Z5861,Z1592,Z1592⟩,⟨Z2522,Z7006,Z2522,Z2522⟩,Z3557⟩,⟨⟨(R u16 Z784 16),(R (R Z5101 u78 78) u86 86),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1886,Z6218,Z1886,Z1886⟩,⟨Z2777,Z7269,Z2777,Z2777⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4570 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1257,Z5301,Z1257,Z1257⟩,⟨Z2155,Z6628,Z2155,Z2155⟩,⟨(R Z3104 u92 92),(R Z7595 u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4821 u87 87) u112 112),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1435 u20 20),Z5678,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u109 Z2322 109),Z6879,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3303,Z7775,Z3303,Z3303⟩⟩,⟨⟨Z512,(R (R Z4987 u56 56) u120 120),Z512,Z512⟩,⟨Z1638,Z5974,Z1638,Z1638⟩,⟨(R u113 Z2554 113),(R Z7072 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5130 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1965,Z6322,Z1965,Z1965⟩,⟨(R (R Z2836 u87 87) u120 120),Z7417,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4696 u56 56) u112 112) u120 120),Z141,Z141⟩,⟨Z1315,(R (R Z5494 u86 86) u112 112),Z1315,Z1315⟩,⟨(R u43 Z2212 43),Z6700,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3181,Z7631,Z3181,Z3181⟩⟩,⟨⟨(R Z347 u87 87),Z4866,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1507 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2361 109),Z6941,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3353,Z7792,Z3353,Z3353⟩⟩,⟨⟨Z589,(R (R Z5025 u56 56) u120 120),Z589,Z589⟩,⟨Z1768,Z6044,Z1768,Z1768⟩,⟨Z2628,Z7149,Z2628,Z2628⟩,Z3756⟩,⟨⟨Z936,(R (R Z5167 u78 78) u112 112),Z936,Z936⟩,⟨Z1989,Z6386,Z1989,Z1989⟩,⟨Z2962,(R Z7447 u92 92),Z2962,Z2962⟩,(R (R Z4108 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4188 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1063 u29 29),(R Z5220 u86 86),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z2046,Z6506,Z2046,Z2046⟩,⟨Z2998,Z7479,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4754 u78 78) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1351,Z5588,Z1351,Z1351⟩,⟨(R u43 Z2243 43),Z6797,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3210,Z7722,Z3210,Z3210⟩⟩,⟨⟨(R u88 Z391 88),(R Z4904 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1552 93),(R Z5823 u112 112),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2509 113),(R Z6993 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩,⟨⟨Z764,(R Z5066 u78 78),Z764,Z764⟩,⟨Z1850,Z6136,Z1850,Z1850⟩,⟨(R u113 Z2718 113),Z7246,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1159,Z5271,Z1159,Z1159⟩,⟨Z2079,(R Z6564 u92 92),Z2079,Z2079⟩,⟨Z3065,Z7535,Z3065,Z3065⟩⟩,⟨⟨Z267,Z4774,Z267,Z267⟩,⟨(R Z1411 u92 92),(R (R Z5647 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2299 45),Z6850,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3267,(R Z7746 u92 92),Z3267,Z3267⟩⟩,⟨⟨Z480,Z4934,Z480,Z480⟩,⟨Z1604,(R Z5866 u112 112),Z1604,Z1604⟩,⟨(R u49 Z2526 49),Z7023,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3581⟩,⟨⟨(R u16 Z788 16),(R (R Z5108 u78 78) u87 87),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u45 Z1892 45),Z6232,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2784 u86 86) u120 120),Z7283,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4580,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1278,(R Z5306 u112 112),Z1278,Z1278⟩,⟨Z2179,Z6646,Z2179,Z2179⟩,⟨(R u109 Z3139 109),Z7599,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z309,Z4828,Z309,Z309⟩,⟨(R u93 Z1493 93),Z5705,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6902,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3315 u112 112) u120 120),Z7779,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4994,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u88 Z1660 88),Z5994,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2558 113),Z7086,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5136 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1975,Z6332,Z1975,Z1975⟩,⟨Z2893,(R Z7434 u92 92),Z2893,Z2893⟩,(R Z4030 u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4716 u56 56) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1319,(R (R (R Z5504 u56 56) u86 86) u120 120),Z1319,Z1319⟩,⟨(R u107 Z2226 107),(R Z6721 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3191,(R Z7691 u92 92),Z3191,Z3191⟩⟩,⟨⟨(R Z352 u87 87),Z4873,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1514 93),(R (R (R Z5779 u56 56) u112 112) u120 120),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6949 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3372,Z7814,Z3372,Z3372⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5047 u56 56) u112 112) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1775,Z6058,Z1775,Z1775⟩,⟨(R (R Z2653 u20 20) u56 56),Z7193,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3762⟩,⟨⟨(R u84 Z970 84),(R (R Z5178 u78 78) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1993,(R Z6410 u92 92),Z1993,Z1993⟩,⟨Z2972,(R Z7451 u92 92),Z2972,Z2972⟩,(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4216,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5231 u56 56) u87 87) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2050,Z6520,Z2050,Z2050⟩,⟨(R u107 Z3028 107),Z7485,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4759 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1355 u92 92),Z5608,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2247 43),Z6812,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3234,Z7728,Z3234,Z3234⟩⟩,⟨⟨(R u1 Z414 1),(R Z4911 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1577,(R (R (R Z5843 u56 56) u112 112) u120 120),Z1577,Z1577⟩,⟨(R u113 Z2513 113),(R Z6997 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3503⟩,⟨⟨(R Z774 u80 80),(R Z5070 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1870,Z6174,Z1870,Z1870⟩,⟨(R u113 Z2726 113),(R Z7250 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4450 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1163,(R (R Z5281 u56 56) u120 120),Z1163,Z1163⟩,⟨(R (R Z2099 u112 112) u120 120),Z6582,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z3076,(R Z7578 u92 92),Z3076,Z3076⟩⟩,⟨⟨Z272,Z4781,Z272,Z272⟩,⟨Z1419,Z5665,Z1419,Z1419⟩,⟨(R u109 Z2314 109),Z6855,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3274,(R Z7759 u92 92),Z3274,Z3274⟩⟩,⟨⟨Z500,(R Z4956 u86 86),Z500,Z500⟩,⟨(R u93 Z1611 93),(R (R Z5870 u56 56) u120 120),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2530 49),Z7030,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3598⟩,⟨⟨(R u16 Z792 16),(R Z5117 u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u109 Z1930 109),Z6306,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2807,Z7400,Z2807,Z2807⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4604 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1304,Z5310,Z1304,Z1304⟩,⟨Z2200,Z6674,Z2200,Z2200⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7603,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z323,Z4848,Z323,Z323⟩,⟨(R u93 Z1497 93),Z5762,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6914,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,Z7783,Z3320,Z3320⟩⟩,⟨⟨(R u107 Z557 107),Z5012,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6010,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7128 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3691⟩,⟨⟨(R Z905 u20 20),(R Z5151 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1981,Z6344,Z1981,Z1981⟩,⟨(R u113 Z2934 113),Z7438,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4733 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1323,(R Z5522 u87 87),Z1323,Z1323⟩,⟨(R u107 Z2230 107),Z6739,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3198,(R Z7696 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z357,(R (R Z4885 u56 56) u120 120),Z357,Z357⟩,⟨(R u93 Z1518 93),(R (R Z5783 u56 56) u120 120),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6961 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3382,Z7832,Z3382,Z3382⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5052 u56 56) u120 120),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1781,Z6078,Z1781,Z1781⟩,⟨(R u84 Z2669 84),Z7199,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3773⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2006,Z6422,Z2006,Z2006⟩,⟨Z2983,Z7455,Z2983,Z2983⟩,(R Z4150 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4168 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2026,Z6438,Z2026,Z2026⟩,⟨Z2989,Z7460,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z184 84),(R Z4746 u112 112),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1333,(R Z5549 u87 87),Z1333,Z1333⟩,⟨(R u107 Z2236 107),Z6760,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3203,Z7701,Z3203,Z3203⟩⟩,⟨⟨(R u16 Z368 16),(R Z4897 u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1537,Z5788,Z1537,Z1537⟩,⟨(R u49 Z2496 49),Z6969,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3432,Z7851,Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5058 u78 78) u86 86),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1827 107),Z6094,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R Z7217 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4350 u86 86) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z5244,Z1103,Z1103⟩,⟨Z2058,(R Z6534 u92 92),Z2058,Z2058⟩,⟨(R u107 Z3041 107),Z7500,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1365,Z5629,Z1365,Z1365⟩,⟨(R u107 Z2270 107),Z6837,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3258,(R Z7734 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1589,(R (R Z5857 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u113 Z2518 113),Z7003,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3521⟩,⟨⟨(R u16 Z780 16),(R (R (R Z5097 u78 78) u86 86) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1882,Z6206,Z1882,Z1882⟩,⟨(R Z2757 u56 56),Z7261,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1168,Z5296,Z1168,Z1168⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6598,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3101 u92 92),(R Z7590 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4812 u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1429,Z5671,Z1429,Z1429⟩,⟨(R u109 Z2319 109),Z6871,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3291,Z7771,Z3291,Z3291⟩⟩,⟨⟨Z509,Z4979,Z509,Z509⟩,⟨Z1626,Z5962,Z1626,Z1626⟩,⟨(R u113 Z2551 113),Z7044,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩,⟨⟨(R u16 Z797 16),(R Z5125 u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1956,Z6316,Z1956,Z1956⟩,⟨Z2830,(R Z7413 u92 92),Z2830,Z2830⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4656 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1311,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1311,Z1311⟩,⟨Z2205,Z6694,Z2205,Z2205⟩,⟨Z3171,Z7626,Z3171,Z3171⟩⟩,⟨⟨Z335,(R Z4863 u112 112),Z335,Z335⟩,⟨(R u93 Z1503 93),Z5771,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2336 45),Z6937,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3339,Z7789,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z577 16),Z5019,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1754,Z6026,Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z7141,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3713⟩,⟨⟨(R u84 Z924 84),(R Z5157 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1986,Z6368,Z1986,Z1986⟩,⟨Z2956,(R Z7444 u92 92),Z2956,Z2956⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,(R Z5192 u78 78),Z1042,Z1042⟩,⟨Z2041,(R Z6494 u92 92),Z2041,Z2041⟩,⟨Z2995,Z7475,Z2995,Z2995⟩⟩,⟨⟨Z189,Z4750,Z189,Z189⟩,⟨Z1342,(R (R (R Z5581 u56 56) u87 87) u120 120),Z1342,Z1342⟩,⟨(R u107 Z2240 107),Z6784,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3207,Z7714,Z3207,Z3207⟩⟩,⟨⟨Z383,Z4901,Z383,Z383⟩,⟨(R Z1542 u29 29),(R (R Z5811 u56 56) u120 120),(R Z1542 u29 29),(R Z1542 u29 29)⟩,⟨(R u113 Z2506 113),Z6988,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨Z688,(R Z5063 u78 78),Z688,Z688⟩,⟨Z1841,Z6112,Z1841,Z1841⟩,⟨(R u113 Z2712 113),(R Z7238 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3811⟩⟩,⟨⟨⟨Z35,(R Z4384 u87 87),Z35,Z35⟩,⟨Z1113,Z5257,Z1113,Z1113⟩,⟨Z2067,(R Z6554 u92 92),Z2067,Z2067⟩,⟨Z3047,Z7532,Z3047,Z3047⟩⟩,⟨⟨Z261,(R Z4769 u86 86),Z261,Z261⟩,⟨(R Z1408 u92 92),(R (R (R Z5643 u56 56) u112 112) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6847 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3263,(R Z7738 u92 92),Z3263,Z3263⟩⟩,⟨⟨Z472,Z4927,Z472,Z472⟩,⟨(R u93 Z1599 93),(R (R (R Z5863 u56 56) u112 112) u120 120),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2523 49),Z7008,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3559⟩,⟨⟨(R u16 Z785 16),(R (R Z5102 u78 78) u87 87),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1887,Z6222,Z1887,Z1887⟩,⟨(R Z2781 u120 120),Z7270,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4572 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1258,(R (R (R Z5303 u56 56) u112 112) u120 120),Z1258,Z1258⟩,⟨Z2175,Z6630,Z2175,Z2175⟩,⟨(R u45 Z3108 45),(R Z7596 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R Z4822 u56 56) u87 87) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1437 u20 20),Z5685,(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u109 Z2323 109),Z6880,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7776,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4988,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u16 Z1644 16),Z5978,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2555 113),Z7073,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5133 u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1970,Z6326,Z1970,Z1970⟩,⟨(R (R Z2837 u87 87) u120 120),Z7419,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,Z3984⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4700 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1316,(R (R (R (R Z5499 u56 56) u86 86) u112 112) u120 120),Z1316,Z1316⟩,⟨(R u43 Z2213 43),Z6708,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3184,Z7632,Z3184,Z3184⟩⟩,⟨⟨(R Z349 u87 87),Z4867,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1509 93),Z5776,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2363 109),Z6942,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3355,Z7793,Z3355,Z3355⟩⟩,⟨⟨Z593,Z5030,Z593,Z593⟩,⟨Z1770,Z6046,Z1770,Z1770⟩,⟨(R (R Z2650 u20 20) u56 56),Z7189,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3758⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5168 u56 56) u78 78) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1990,Z6394,Z1990,Z1990⟩,⟨Z2965,(R Z7448 u92 92),Z2965,Z2965⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4200 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1065,(R Z5221 u86 86),Z1065,Z1065⟩,⟨Z2047,Z6510,Z2047,Z2047⟩,⟨(R u43 Z3005 43),Z7481,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4755 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1352,Z5590,Z1352,Z1352⟩,⟨(R u43 Z2244 43),Z6800,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3211,Z7723,Z3211,Z3211⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4906 u78 78) u86 86),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1558,(R (R (R Z5828 u56 56) u112 112) u120 120),Z1558,Z1558⟩,⟨(R u113 Z2510 113),(R Z6994 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩,⟨⟨Z767,(R Z5067 u78 78),Z767,Z767⟩,⟨Z1853,Z6154,Z1853,Z1853⟩,⟨(R u113 Z2719 113),Z7247,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4408 u56 56) u87 87) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1160,(R Z5272 u112 112),Z1160,Z1160⟩,⟨Z2082,(R Z6566 u92 92),Z2082,Z2082⟩,⟨Z3067,Z7536,Z3067,Z3067⟩⟩,⟨⟨Z268,Z4778,Z268,Z268⟩,⟨Z1414,(R (R Z5648 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2300 45),Z6851,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3268,(R Z7747 u92 92),Z3268,Z3268⟩⟩,⟨⟨Z488,Z4936,Z488,Z488⟩,⟨Z1605,(R Z5867 u112 112),Z1605,Z1605⟩,⟨(R u49 Z2527 49),Z7026,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3582⟩,⟨⟨(R u16 Z789 16),(R (R (R Z5110 u78 78) u87 87) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u109 Z1918 109),Z6294,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2785 u86 86),Z7288,(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4584,Z88,Z88⟩,⟨(R u93 Z1281 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2195,Z6658,Z2195,Z2195⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7600,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z320,(R Z4833 u112 112),Z320,Z320⟩,⟨(R u93 Z1494 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2327 109),Z6906,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7780,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4998 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u88 Z1666 88),Z6002,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨Z2574,Z7098,Z2574,Z2574⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5137 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1976,Z6334,Z1976,Z1976⟩,⟨(R u49 Z2902 49),Z7435,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4032 u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4720 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1320,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1320,Z1320⟩,⟨(R u107 Z2227 107),Z6722,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3193,(R Z7692 u92 92),Z3193,Z3193⟩⟩,⟨⟨Z353,(R Z4878 u112 112),Z353,Z353⟩,⟨(R u93 Z1515 93),(R Z5780 u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6950,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3373,Z7817,Z3373,Z3373⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5048 u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1778,(R Z6062 u92 92),Z1778,Z1778⟩,⟨(R (R Z2654 u20 20) u56 56),Z7194,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3763⟩,⟨⟨(R u84 Z971 84),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1994,Z6414,Z1994,Z1994⟩,⟨Z2973,(R Z7452 u92 92),Z2973,Z2973⟩,(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4228,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5234 u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2051,Z6526,Z2051,Z2051⟩,⟨(R u107 Z3031 107),Z7487,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4760 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1359 u92 92),Z5610,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2248 43),Z6817,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3236,Z7729,Z3236,Z3236⟩⟩,⟨⟨(R u65 Z434 65),(R Z4912 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1579,(R (R Z5847 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u113 Z2514 113),(R Z6999 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩,⟨⟨(R Z775 u80 80),(R Z5071 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1875,Z6178,Z1875,Z1875⟩,⟨Z2731,(R Z7251 u92 92),Z2731,Z2731⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4476,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1164,Z5286,Z1164,Z1164⟩,⟨(R (R Z2100 u112 112) u120 120),Z6586,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z3089,Z7579,Z3089,Z3089⟩⟩,⟨⟨Z273,Z4782,Z273,Z273⟩,⟨Z1420,(R Z5667 u112 112),Z1420,Z1420⟩,⟨(R u109 Z2315 109),Z6857,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3276,(R Z7764 u92 92),Z3276,Z3276⟩⟩,⟨⟨Z501,(R (R Z4961 u86 86) u112 112),Z501,Z501⟩,⟨(R u93 Z1614 93),(R (R Z5871 u56 56) u120 120),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2531 49),Z7032,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3599⟩,⟨⟨(R u16 Z793 16),(R Z5119 u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u109 Z1931 109),Z6308,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2808 u56 56),(R Z7401 u92 92),(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4616,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R (R Z5421 u86 86) u87 87),Z1307,Z1307⟩,⟨Z2201,Z6676,Z2201,Z2201⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7604,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z328,Z4859,Z328,Z328⟩,⟨(R u93 Z1498 93),(R Z5763 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),Z6915,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3322,Z7784,Z3322,Z3322⟩⟩,⟨⟨(R u107 Z558 107),Z5015,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6014,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7135 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3707⟩,⟨⟨(R Z906 u20 20),(R (R Z5152 u78 78) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1982,Z6346,Z1982,Z1982⟩,⟨(R u113 Z2937 113),Z7440,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨Z176,Z4734,Z176,Z176⟩,⟨Z1324,(R (R Z5527 u87 87) u112 112),Z1324,Z1324⟩,⟨(R u107 Z2232 107),Z6742,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3199,Z7697,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z358 16),(R Z4889 u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1519,(R (R Z5784 u56 56) u120 120),Z1519,Z1519⟩,⟨(R u16 Z2455 16),Z6962,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3385,Z7839,Z3385,Z3385⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5053 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1782,Z6082,Z1782,Z1782⟩,⟨(R u84 Z2670 84),Z7200,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3774⟩,⟨⟨(R u84 Z1019 84),(R (R Z5184 u78 78) u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2017,Z6426,Z2017,Z2017⟩,⟨Z2984,Z7456,Z2984,Z2984⟩,(R Z4152 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4170 u78 78) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2032,Z6442,Z2032,Z2032⟩,⟨Z2991,Z7464,Z2991,Z2991⟩⟩,⟨⟨Z185,(R (R Z4747 u56 56) u120 120),Z185,Z185⟩,⟨Z1338,(R (R (R Z5562 u56 56) u87 87) u120 120),Z1338,Z1338⟩,⟨(R u107 Z2237 107),Z6763,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3204,Z7703,Z3204,Z3204⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4898 u56 56) u120 120),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1539,(R (R Z5792 u56 56) u120 120),Z1539,Z1539⟩,⟨(R u49 Z2499 49),Z6970,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3439,Z7852,Z3439,Z3439⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z5059 u78 78) u87 87),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u107 Z1828 107),Z6098,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),Z7218,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4352 u86 86) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,Z5245,Z1104,Z1104⟩,⟨Z2060,(R Z6542 u92 92),Z2060,Z2060⟩,⟨(R u107 Z3042 107),(R Z7522 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4765 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1397,(R Z5633 u112 112),Z1397,Z1397⟩,⟨(R u107 Z2271 107),(R Z6839 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3260,(R Z7735 u92 92),Z3260,Z3260⟩⟩,⟨⟨Z455,(R Z4918 u78 78),Z455,Z455⟩,⟨Z1590,(R (R Z5858 u56 56) u120 120),Z1590,Z1590⟩,⟨(R u113 Z2519 113),Z7004,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3553⟩,⟨⟨(R u16 Z781 16),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1884,Z6210,Z1884,Z1884⟩,⟨Z2759,Z7263,Z2759,Z2759⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z5299 u56 56) u120 120),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6600,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3102 u92 92),(R Z7592 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4814 u87 87),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1432,Z5672,Z1432,Z1432⟩,⟨(R u109 Z2320 109),Z6872,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3294,Z7772,Z3294,Z3294⟩⟩,⟨⟨(R Z510 u78 78),Z4981,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u16 Z1631 16),Z5970,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2552 113),Z7051,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5128 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1959,Z6318,Z1959,Z1959⟩,⟨(R Z2834 u120 120),Z7414,(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4676 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1312,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1312,Z1312⟩,⟨Z2206,Z6696,Z2206,Z2206⟩,⟨Z3176,Z7628,Z3176,Z3176⟩⟩,⟨⟨Z341,(R (R Z4864 u56 56) u120 120),Z341,Z341⟩,⟨(R u93 Z1504 93),Z5772,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2339 45),Z6938,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3351,Z7790,Z3351,Z3351⟩⟩,⟨⟨Z579,Z5021,Z579,Z579⟩,⟨Z1755,Z6034,Z1755,Z1755⟩,⟨(R u113 Z2617 113),Z7142,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3715⟩,⟨⟨(R u84 Z925 84),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1987,Z6378,Z1987,Z1987⟩,⟨Z2958,(R Z7445 u92 92),Z2958,Z2958⟩,(R Z4102 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4180 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1045,(R (R Z5217 u86 86) u112 112),Z1045,Z1045⟩,⟨Z2043,(R Z6496 u92 92),Z2043,Z2043⟩,⟨Z2996,Z7477,Z2996,Z2996⟩⟩,⟨⟨Z194,(R Z4751 u78 78),Z194,Z194⟩,⟨Z1343,(R (R (R Z5582 u56 56) u87 87) u120 120),Z1343,Z1343⟩,⟨(R u107 Z2241 107),Z6789,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3208,Z7716,Z3208,Z3208⟩⟩,⟨⟨(R u88 Z385 88),Z4902,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1546 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2507 113),Z6990,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3493⟩,⟨⟨(R u16 Z732 16),(R Z5064 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1847,Z6118,Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z7242,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4402 u87 87) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5268,Z1114,Z1114⟩,⟨(R Z2072 u56 56),(R Z6556 u92 92),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3052,Z7533,Z3052,Z3052⟩⟩,⟨⟨Z262,(R Z4770 u87 87),Z262,Z262⟩,⟨(R Z1409 u92 92),(R Z5644 u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2278 107),Z6848,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3264,(R Z7739 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z475,(R Z4932 u112 112),Z475,Z475⟩,⟨(R u93 Z1601 93),(R (R (R Z5864 u56 56) u112 112) u120 120),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2524 49),Z7012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3561⟩,⟨⟨(R u16 Z786 16),(R (R Z5103 u78 78) u87 87),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1888,Z6226,Z1888,Z1888⟩,⟨(R (R Z2782 u86 86) u120 120),Z7271,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4574 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1275 u29 29),(R Z5304 u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2176,Z6634,Z2176,Z2176⟩,⟨(R u109 Z3134 109),Z7597,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z300,(R Z4823 u87 87),Z300,Z300⟩,⟨(R Z1438 u20 20),Z5695,(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R u109 Z2324 109),Z6883,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3313 u112 112),Z7777,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u107 Z545 107),Z4992,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1647 u24 24),Z5986,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2556 113),Z7078,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1972,Z6328,Z1972,Z1972⟩,⟨(R (R Z2838 u87 87) u120 120),Z7421,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R Z3996 u87 87)⟩⟩,⟨⟨⟨Z163,(R Z4704 u112 112),Z163,Z163⟩,⟨Z1317,(R (R Z5501 u86 86) u112 112),Z1317,Z1317⟩,⟨(R u43 Z2222 43),Z6710,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3188,(R Z7688 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R Z350 u87 87),Z4868,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1510 93),Z5777,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6944,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3357,Z7795,Z3357,Z3357⟩⟩,⟨⟨Z606,(R (R Z5032 u56 56) u120 120),Z606,Z606⟩,⟨Z1772,Z6050,Z1772,Z1772⟩,⟨(R (R Z2651 u20 20) u56 56),Z7191,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3759⟩,⟨⟨(R Z959 u20 20),(R Z5169 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1991,Z6398,Z1991,Z1991⟩,⟨Z2968,(R Z7449 u92 92),Z2968,Z2968⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4202,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1067 u29 29),(R Z5223 u87 87),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2048,Z6514,Z2048,Z2048⟩,⟨(R u43 Z3009 43),Z7482,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4756 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R Z5593 u112 112),Z1353,Z1353⟩,⟨(R u43 Z2245 43),(R Z6808 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3220,Z7725,Z3220,Z3220⟩⟩,⟨⟨(R u88 Z398 88),(R Z4908 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z5834 u56 56) u120 120),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u113 Z2511 113),(R Z6995 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨(R Z772 u80 80),(R (R Z5068 u78 78) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1856,Z6156,Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R Z7248 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4422,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1161,(R (R Z5273 u56 56) u120 120),Z1161,Z1161⟩,⟨Z2088,(R Z6568 u92 92),Z2088,Z2088⟩,⟨Z3070,Z7538,Z3070,Z3070⟩⟩,⟨⟨Z269,(R Z4779 u112 112),Z269,Z269⟩,⟨Z1416,(R (R Z5649 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u45 Z2309 45),Z6852,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3270,(R Z7750 u92 92),Z3270,Z3270⟩⟩,⟨⟨Z489,(R Z4953 u86 86),Z489,Z489⟩,⟨Z1608,(R Z5868 u112 112),Z1608,Z1608⟩,⟨(R u49 Z2528 49),Z7027,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3585⟩,⟨⟨(R u16 Z790 16),(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u109 Z1924 109),Z6298,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2786 u86 86) u120 120),Z7289,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4588,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2196,Z6660,Z2196,Z2196⟩,⟨(R u109 Z3143 109),Z7601,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z321,Z4839,Z321,Z321⟩,⟨(R u93 Z1495 93),Z5758,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R Z6907 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,Z7781,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z554 107),Z4999,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1674 u80 80) u92 92),Z6006,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2576 49),Z7119,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩,⟨⟨Z883,(R Z5148 u78 78),Z883,Z883⟩,⟨Z1979,Z6336,Z1979,Z1979⟩,⟨(R u113 Z2924 113),Z7436,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4728,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1321,(R Z5511 u87 87),Z1321,Z1321⟩,⟨(R u107 Z2228 107),Z6725,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3195,(R Z7693 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z354,(R (R Z4879 u56 56) u120 120),Z354,Z354⟩,⟨(R u93 Z1516 93),(R Z5781 u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6958,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,Z7828,Z3375,Z3375⟩⟩,⟨⟨(R Z615 u92 92),(R Z5049 u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1779,Z6066,Z1779,Z1779⟩,⟨(R u84 Z2663 84),Z7196,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3765⟩,⟨⟨Z982,(R Z5180 u78 78),Z982,Z982⟩,⟨Z1995,Z6416,Z1995,Z1995⟩,⟨Z2975,Z7453,Z2975,Z2975⟩,(R (R Z4136 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4236 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1100,Z5241,Z1100,Z1100⟩,⟨Z2053,Z6528,Z2053,Z2053⟩,⟨(R u107 Z3033 107),Z7488,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4761 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1360,Z5614,Z1360,Z1360⟩,⟨(R u43 Z2249 43),Z6830,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3246,Z7730,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z437 65),(R Z4913 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1580,(R (R Z5849 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u113 Z2515 113),(R Z7000 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨Z776,(R Z5072 u78 78),Z776,Z776⟩,⟨Z1876,Z6182,Z1876,Z1876⟩,⟨Z2734,(R Z7253 u92 92),Z2734,Z2734⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4494 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1165,(R (R Z5288 u56 56) u120 120),Z1165,Z1165⟩,⟨(R (R Z2101 u112 112) u120 120),Z6588,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z3092,Z7584,Z3092,Z3092⟩⟩,⟨⟨Z277,Z4783,Z277,Z277⟩,⟨Z1423,(R (R Z5668 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u109 Z2316 109),Z6863,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3277,(R Z7765 u92 92),Z3277,Z3277⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4962 u56 56) u86 86) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1617,Z5872,Z1617,Z1617⟩,⟨(R u49 Z2532 49),Z7033,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3602⟩,⟨⟨(R u16 Z794 16),(R (R Z5122 u78 78) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1939,(R Z6310 u92 92),Z1939,Z1939⟩,⟨(R Z2809 u56 56),Z7402,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4632 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1308,(R Z5435 u86 86),Z1308,Z1308⟩,⟨Z2202,Z6682,Z2202,Z2202⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7608,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z330,Z4860,Z330,Z330⟩,⟨(R u93 Z1499 93),(R (R Z5764 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),Z6933,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3324,Z7786,Z3324,Z3324⟩⟩,⟨⟨Z559,(R Z5016 u112 112),Z559,Z559⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6016,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2612 113),Z7138,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1983,Z6348,Z1983,Z1983⟩,⟨Z2942,Z7441,Z2942,Z2942⟩,(R Z4068 u87 87)⟩⟩,⟨⟨⟨Z178,Z4738,Z178,Z178⟩,⟨Z1325,(R (R Z5546 u87 87) u112 112),Z1325,Z1325⟩,⟨(R u107 Z2233 107),Z6751,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3200,Z7698,Z3200,Z3200⟩⟩,⟨⟨Z360,(R (R (R Z4894 u56 56) u112 112) u120 120),Z360,Z360⟩,⟨Z1533,(R (R Z5785 u56 56) u120 120),Z1533,Z1533⟩,⟨Z2456,Z6963,Z2456,Z2456⟩,⟨Z3388,Z7842,Z3388,Z3388⟩⟩,⟨⟨(R u109 Z659 109),Z5054,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1789 43),Z6086,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u84 Z2674 84),Z7201,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3793⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5185 u78 78) u112 112),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2018,Z6430,Z2018,Z2018⟩,⟨Z2985,Z7457,Z2985,Z2985⟩,(R Z4160 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4172 u78 78) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z5190 u78 78),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2035,Z6446,Z2035,Z2035⟩,⟨Z2993,Z7466,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z186 84),Z4748,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1340,(R (R Z5572 u87 87) u112 112),Z1340,Z1340⟩,⟨(R u107 Z2238 107),Z6782,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3205,Z7704,Z3205,Z3205⟩⟩,⟨⟨Z380,(R (R Z4899 u56 56) u120 120),Z380,Z380⟩,⟨(R Z1540 u29 29),(R (R Z5798 u56 56) u120 120),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u49 Z2502 49),(R Z6982 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3488⟩,⟨⟨(R u16 Z683 16),(R Z5060 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1837,Z6100,Z1837,Z1837⟩,⟨(R u49 Z2694 49),Z7225,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4354 u56 56) u86 86) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5248,Z1105,Z1105⟩,⟨Z2062,(R Z6546 u92 92),Z2062,Z2062⟩,⟨(R u107 Z3044 107),(R Z7527 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z247,(R Z4766 u78 78),Z247,Z247⟩,⟨Z1403,(R Z5638 u112 112),Z1403,Z1403⟩,⟨(R u107 Z2272 107),(R Z6842 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3261,(R Z7736 u92 92),Z3261,Z3261⟩⟩,⟨⟨Z459,(R Z4919 u78 78),Z459,Z459⟩,⟨Z1591,(R (R Z5859 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u113 Z2521 113),Z7005,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3555⟩,⟨⟨(R u16 Z782 16),(R (R Z5100 u78 78) u86 86),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1885,Z6214,Z1885,Z1885⟩,⟨Z2768,Z7264,Z2768,Z2768⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u88 (R (R Z1251 u86 86) u87 87) 88) u120 120),Z5300,(R (R u88 (R (R Z1251 u86 86) u87 87) 88) u120 120),(R (R u88 (R (R Z1251 u86 86) u87 87) 88) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6616,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3103 u92 92),(R Z7593 u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4816 u87 87),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1434 u20 20),Z5674,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2321 109),Z6873,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3297,Z7773,Z3297,Z3297⟩⟩,⟨⟨(R Z511 u78 78),(R Z4986 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u16 Z1637 16),Z5972,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2553 113),Z7071,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5129 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,Z6320,Z1962,Z1962⟩,⟨(R (R Z2835 u87 87) u120 120),Z7415,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,Z3976⟩⟩,⟨⟨⟨Z139,(R (R (R Z4694 u56 56) u112 112) u120 120),Z139,Z139⟩,⟨Z1314,(R Z5485 u86 86),Z1314,Z1314⟩,⟨(R u43 Z2211 43),Z6698,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3180,Z7629,Z3180,Z3180⟩⟩,⟨⟨Z344,Z4865,Z344,Z344⟩,⟨(R u93 Z1506 93),(R Z5774 u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2360 109),Z6940,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3352,Z7791,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z582 16),(R Z5024 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1756,Z6042,Z1756,Z1756⟩,⟨Z2626,Z7144,Z2626,Z2626⟩,Z3716⟩,⟨⟨(R Z934 u86 86),(R Z5166 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1988,Z6382,Z1988,Z1988⟩,⟨Z2959,(R Z7446 u92 92),Z2959,Z2959⟩,(R Z4104 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4184 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1046,Z1046⟩,⟨Z2044,Z6498,Z2044,Z2044⟩,⟨Z2997,Z7478,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4753 u78 78) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1350,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1350,Z1350⟩,⟨Z2242,Z6792,Z2242,Z2242⟩,⟨Z3209,Z7721,Z3209,Z3209⟩⟩,⟨⟨(R u88 Z389 88),Z4903,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1549 93),(R (R Z5819 u56 56) u120 120),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2508 113),(R Z6992 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨Z761,(R Z5065 u78 78),Z761,Z761⟩,⟨Z1849,Z6134,Z1849,Z1849⟩,⟨(R u113 Z2714 113),Z7244,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4404 u87 87) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1115,Z5269,Z1115,Z1115⟩,⟨Z2076,(R Z6562 u92 92),Z2076,Z2076⟩,⟨Z3063,Z7534,Z3063,Z3063⟩⟩,⟨⟨Z263,Z4772,Z263,Z263⟩,⟨(R Z1410 u92 92),(R Z5645 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2297 45),Z6849,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3265,(R Z7740 u92 92),Z3265,Z3265⟩⟩,⟨⟨Z478,(R (R Z4933 u56 56) u120 120),Z478,Z478⟩,⟨(R u93 Z1602 93),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2525 49),Z7021,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3570⟩,⟨⟨(R u16 Z787 16),(R (R Z5105 u78 78) u87 87),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1889,Z6230,Z1889,Z1889⟩,⟨(R (R Z2783 u86 86) u120 120),Z7282,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4576 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1276 u29 29),(R Z5305 u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2178,Z6638,Z2178,Z2178⟩,⟨(R u109 Z3137 109),Z7598,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z308,(R Z4825 u87 87),Z308,Z308⟩,⟨(R Z1439 u20 20),(R (R (R Z5698 u56 56) u112 112) u120 120),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u109 Z2325 109),Z6892,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3314 u112 112) u120 120),Z7778,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4993,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u88 Z1653 88),(R Z5990 u92 92),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2557 113),Z7081,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5135 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1973,Z6330,Z1973,Z1973⟩,⟨(R Z2839 u87 87),Z7422,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z4012⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4708 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1318,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1318,Z1318⟩,⟨(R u43 Z2225 43),Z6712,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3189,(R Z7690 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4872 u56 56) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1513 93),Z5778,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6945,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3359,Z7796,Z3359,Z3359⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5043 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1774,Z6052,Z1774,Z1774⟩,⟨(R Z2652 u20 20),(R Z7192 u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3761⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1992,Z6406,Z1992,Z1992⟩,⟨Z2971,(R Z7450 u92 92),Z2971,Z2971⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4214,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1068 u29 29),(R Z5225 u87 87),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2049,Z6518,Z2049,Z2049⟩,⟨(R u43 Z3018 43),Z7484,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4758 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1354 u92 92),Z5595,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2246 43),Z6809,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3232,Z7726,Z3232,Z3232⟩⟩,⟨⟨(R Z401 u80 80),(R Z4909 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1572,(R Z5838 u112 112),Z1572,Z1572⟩,⟨(R u113 Z2512 113),(R Z6996 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1866,Z6168,Z1866,Z1866⟩,⟨(R u113 Z2725 113),(R Z7249 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4432,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1162,Z5274,Z1162,Z1162⟩,⟨(R (R Z2096 u112 112) u120 120),Z6574,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3075,Z7563,Z3075,Z3075⟩⟩,⟨⟨Z270,(R (R Z4780 u56 56) u120 120),Z270,Z270⟩,⟨Z1417,Z5663,Z1417,Z1417⟩,⟨(R u109 Z2313 109),Z6853,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3271,(R Z7752 u92 92),Z3271,Z3271⟩⟩,⟨⟨Z499,(R Z4954 u86 86),Z499,Z499⟩,⟨(R u93 Z1610 93),(R (R Z5869 u56 56) u120 120),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2529 49),Z7029,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3587⟩,⟨⟨(R u16 Z791 16),(R Z5115 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u109 Z1925 109),Z6300,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,Z7292,Z2787,Z2787⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4600,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1293 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z6672,Z2199,Z2199⟩,⟨(R u109 Z3145 109),Z7602,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z322,(R Z4844 u112 112),Z322,Z322⟩,⟨(R u93 Z1496 93),Z5759,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6908,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z7782,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z556 107),Z5000,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6008,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),Z7126,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩,⟨⟨(R Z904 u20 20),(R Z5149 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1980,Z6342,Z1980,Z1980⟩,⟨(R u113 Z2928 113),Z7437,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,Z4732,Z172,Z172⟩,⟨Z1322,(R (R Z5516 u87 87) u112 112),Z1322,Z1322⟩,⟨(R u107 Z2229 107),Z6730,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3197,(R Z7695 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z355 16),(R Z4884 u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1517 93),(R Z5782 u112 112),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6960,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3378,Z7829,Z3378,Z3378⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5050 u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1780,Z6074,Z1780,Z1780⟩,⟨(R u84 Z2664 84),Z7198,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3767⟩,⟨⟨(R Z988 u87 87),(R Z5181 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1996,Z6418,Z1996,Z1996⟩,⟨Z2978,Z7454,Z2978,Z2978⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4240 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z5242 u112 112),Z1101,Z1101⟩,⟨Z2054,Z6530,Z2054,Z2054⟩,⟨(R u107 Z3035 107),(R Z7491 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4762 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1361,Z5616,Z1361,Z1361⟩,⟨(R u43 Z2251 43),Z6833,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3252,Z7732,Z3252,Z3252⟩⟩,⟨⟨(R u65 Z440 65),(R Z4915 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1581,(R (R (R Z5853 u56 56) u112 112) u120 120),Z1581,Z1581⟩,⟨(R u113 Z2516 113),Z7001,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩,⟨⟨(R u16 Z778 16),(R (R (R Z5088 u78 78) u86 86) u87 87),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1877,(R Z6194 u92 92),Z1877,Z1877⟩,⟨Z2754,(R Z7255 u92 92),Z2754,Z2754⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4496 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1166,(R Z5293 u112 112),Z1166,Z1166⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6592,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3099,Z7586,Z3099,Z3099⟩⟩,⟨⟨Z286,(R (R Z4808 u86 86) u112 112),Z286,Z286⟩,⟨Z1425,Z5669,Z1425,Z1425⟩,⟨(R u109 Z2317 109),Z6869,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3280,(R Z7768 u92 92),Z3280,Z3280⟩⟩,⟨⟨(R Z507 u78 78),(R Z4964 u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1623 u87 87),Z5954,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2549 113),Z7035,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨(R u16 Z795 16),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1943,(R Z6312 u92 92),Z1943,Z1943⟩,⟨(R Z2810 u56 56),Z7410,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4636 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1309,(R (R Z5438 u86 86) u112 112),Z1309,Z1309⟩,⟨Z2203,Z6686,Z2203,Z2203⟩,⟨Z3158,Z7617,Z3158,Z3158⟩⟩,⟨⟨Z331,Z4861,Z331,Z331⟩,⟨(R u93 Z1500 93),Z5765,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2334 45),Z6935,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,Z7787,Z3325,Z3325⟩⟩,⟨⟨Z565,(R (R Z5017 u56 56) u120 120),Z565,Z565⟩,⟨Z1731,Z6018,Z1731,Z1731⟩,⟨(R u113 Z2613 113),Z7139,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩,⟨⟨Z908,(R Z5154 u78 78),Z908,Z908⟩,⟨Z1984,Z6350,Z1984,Z1984⟩,⟨Z2946,Z7442,Z2946,Z2946⟩,Z4076⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4741,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1326,(R (R (R Z5547 u56 56) u87 87) u120 120),Z1326,Z1326⟩,⟨(R u107 Z2234 107),Z6755,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3201,Z7699,Z3201,Z3201⟩⟩,⟨⟨(R u16 Z364 16),(R Z4895 u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1534,Z5786,Z1534,Z1534⟩,⟨(R u49 Z2490 49),Z6965,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3413,Z7844,Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5055,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u107 Z1815 107),Z6088,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2675 u120 120),Z7206,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3794⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5186 u78 78) u112 112),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2020,Z6434,Z2020,Z2020⟩,⟨Z2986,Z7458,Z2986,Z2986⟩,(R Z4164 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26072 ok26072)
