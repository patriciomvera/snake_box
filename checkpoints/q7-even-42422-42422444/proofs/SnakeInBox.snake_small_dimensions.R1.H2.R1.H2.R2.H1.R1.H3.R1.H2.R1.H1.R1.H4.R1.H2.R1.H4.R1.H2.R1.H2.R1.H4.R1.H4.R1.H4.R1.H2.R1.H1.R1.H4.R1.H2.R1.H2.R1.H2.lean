import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s30658 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 6862900443329807499280) (lf 90167872995364) (lf 122889)) (node (lf 8781505959233624260750) (lf 7896026213243641315372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 141296774299662) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991730552880) (lf 76967558955020) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44531361882121) (lf 7895990173451506008088) (lf 909835981883523142) (lf 44531361882121)) (node (lf 12685107371) (lf 9372062977818008420398) (lf 12685107371) (lf 12685107371)) (node (lf 67626206978075) (lf 891802896977936420) (lf 67626206978075) (lf 67626206978075)) (node (lf 14020102025499227422780) (lf 765690009897746446) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52231030431767) (lf 8043600157037493141532) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105529) (lf 9298239987019668127816) (lf 2105529) (lf 2105529)) (node (lf 1810649) (lf 1044943976006484038) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 91262015455254) (lf 3490079) (lf 3490079))) (node (node (lf 1400875) (lf 9371783745845017919518) (lf 1400875) (lf 1400875)) (node (lf 128657491853515) (lf 141296371187720) (lf 128657491853515) (lf 128657491853515)) (node (lf 15772246187) (lf 909801896485748744) (lf 15772246187) (lf 15772246187)) (node (lf 3408225) (lf 137447141720086) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110511187435657) (lf 7895990169053459496976) (lf 9224263840848648126502) (lf 110511187435657)) (node (lf 11879686289) (lf 9150503889449974857772) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846528083) (lf 141302814277652) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16711852213) (lf 747674511876603916) (lf 16711852213) (lf 16711852213))) (node (node (lf 46732801155093) (lf 8855401009271242670104) (lf 1071967769371230282) (lf 46732801155093)) (node (lf 8389107741) (lf 8855401025763917086774) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 882796797234806822) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099197104318) (lf 1071934784559497230) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351717) (lf 9150485866255372320796) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 9298276018015710412876) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 1157554860163170378) (lf 15638241477) (lf 15638241477)) (node (lf 3326251) (lf 1062939679260966934) (lf 3326251) (lf 3326251))) (node (node (lf 59926403964941) (lf 9150666011339979096094) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793849541) (lf 1157552656710696968) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057823917) (lf 74772293828616) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342703) (lf 93466407551002) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1207006484530167821) (lf 9372026932528314974224) (lf 882798993372381226) (lf 1207006484530167821)) (node (lf 12685058213) (lf 9298239971626505338924) (lf 12685058213) (lf 12685058213)) (node (lf 47834326425623) (lf 8657715222) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 1125976880844816396) (lf 8523800663) (lf 8523800663))) (node (node (lf 118759605141657) (lf 7822131141761518780444) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228243487) (lf 8043699252721969889338) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 141298385207334) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 7919058964) (lf 3416479) (lf 3416479))) (node (node (lf 1324087980348211239) (lf 6715371534432717832222) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57730333745221) (lf 9372081009808703979598) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1157555961688080488) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 1125993373518610454) (lf 3547567) (lf 3547567))) (node (node (lf 130304812884133) (lf 7600959370658021179432) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 1157516373094875148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 882780299258789896) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539321) (lf 7919517722) (lf 3539321) (lf 3539321)))) (node (node (node (lf 43433863553039) (lf 6198817661073102192664) (lf 1071950177722286122) (lf 43433863553039)) (node (lf 12416639157) (lf 9298077843139431333934) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 141300800765978) (lf 8120901705) (lf 8120901705)) (node (lf 8523833435) (lf 78070828711950) (lf 8523833435) (lf 8523833435))) (node (node (lf 85837127663781805736280084) (lf 6862963500321660567580) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 9371927876426256826426) (lf 499769) (lf 499769)) (node (lf 17114587343) (lf 141298653642794) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 107760058925076) (lf 3277077) (lf 3277077))) (node (node (lf 89464347826477860678582280) (lf 8043591150937750011934) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 9298239996915272777818) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 6051162634893771505672) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342667) (lf 111056177938454) (lf 3342667) (lf 3342667))) (node (node (lf 97318524510351) (lf 9298122875837170237480) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 1157562552583929868) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 1071931485487513608) (lf 140203773452495) (lf 140203773452495)) (node (lf 5756068777307456864272) (lf 7305793448880598712356) (lf 5756068777307456864272) (lf 5756068777307456864272))))) (node (node (node (node (lf 188431) (lf 7895918111459421437968) (lf 1125990074984349732) (lf 188431)) (node (lf 3288719377) (lf 8043618180232095678508) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 1157554856136638478) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856689) (lf 882782497342144524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 82209907429036952849055752) (lf 9150404799263056248856) (lf 1071965570347974726) (lf 82209907429036952849055752)) (node (lf 16845889723) (lf 9298239976024551850036) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694811) (lf 90170758676516) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599005) (lf 882783600209592334) (lf 16980599005) (lf 16980599005))) (node (node (lf 122056529404046) (lf 7600896313666168111132) (lf 122056529404046) (lf 122056529404046)) (node (lf 9445588753034933305504) (lf 9372081006510169096264) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 1071965573770756166) (lf 1777873) (lf 1777873)) (node (lf 3260709) (lf 111055640674326) (lf 3260709) (lf 3260709))) (node (node (lf 163831125213227) (lf 9371864810638310735902) (lf 163831125213227) (lf 163831125213227)) (node (lf 59928551710789) (lf 747686057956655112) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 738665108095549448) (lf 68727060930605) (lf 68727060930605)) (node (lf 3514795) (lf 90167872618522) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109961364504713) (lf 7600959357463881646096) (lf 9224281855247157641254) (lf 109961364504713)) (node (lf 16174686353) (lf 8043708252224643252268) (lf 16174686353) (lf 16174686353)) (node (lf 51132995510293) (lf 17247191062) (lf 51132995510293) (lf 51132995510293)) (node (lf 15369674933) (lf 882782500697964556) (lf 15369674933) (lf 15369674933))) (node (node (lf 2080579607) (lf 9298239960631389061144) (lf 1126010965705277514) (lf 2080579607)) (node (lf 16980091067) (lf 8855419040162426601526) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 909818394999078950) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 91262015422484) (lf 1056893) (lf 1056893))) (node (node (lf 160532187643941) (lf 9371864809538799108124) (lf 160532187643941) (lf 160532187643941)) (node (lf 118211393167559) (lf 8855401038958056620110) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 141300801126474) (lf 15906676901) (lf 15906676901)) (node (lf 3522861) (lf 909818389160312854) (lf 3522861) (lf 3522861))) (node (node (lf 90673421238059478307602444) (lf 8855211866882985787432) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871693) (lf 1157555955245629448) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 7231862342004387381256) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457393) (lf 107760058925082) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112711552966797) (lf 5829873772398985314328) (lf 8707755008982864412714) (lf 112711552966797)) (node (lf 12685058213) (lf 7896026214343152943150) (lf 12685058213) (lf 12685058213)) (node (lf 122060287959238) (lf 141303082745878) (lf 122060287959238) (lf 122060287959238)) (node (lf 13872528070710259286072) (lf 78073244581902) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50029859676187) (lf 9150296715071022415900) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 8043708259921224646714) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 891806195512819754) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 90165456699412) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 6862963501421172195358) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485861384) (lf 9372026969911710318676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361844068098120) (lf 1157562558757945448) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260741) (lf 1044942872669356054) (lf 3260741) (lf 3260741))) (node (node (lf 8707709976289488486564) (lf 9371846801737359360040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61029271330891) (lf 1157532865769537548) (lf 61029271330891) (lf 61029271330891)) (node (lf 1648386740367253550) (lf 882780301674709000) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3391869) (lf 129750291808282) (lf 3391869) (lf 3391869)))) (node (node (node (lf 96217938927759) (lf 8043492068447412797464) (lf 8560181070686570725444) (lf 96217938927759)) (node (lf 12416622761) (lf 9150512897748741242926) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 141303082745882) (lf 14564384969) (lf 14564384969)) (node (lf 139105067163835) (lf 738668409717555214) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 103364831715468) (lf 8855211860285916020764) (lf 103364831715468) (lf 103364831715468)) (node (lf 96718788214909369626001440) (lf 9150503904843137646664) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 909834887673495620) (lf 778321) (lf 778321)) (node (lf 3424537) (lf 1126008766681628692) (lf 3424537) (lf 3424537))) (node (node (lf 92919941079177) (lf 8855256897381701435422) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 9372063014101892137072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150634525732254580904) (lf 8559919828922833928200) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539277) (lf 111058593857558) (lf 3539277) (lf 3539277))) (node (node (lf 105015105904807) (lf 9298239969427482083368) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532684431) (lf 1157515273717448718) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 1062924286769856520) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 7526956208386795044880) (lf 9224254832549881741348) (lf 7526956208386795044880) (lf 7526956208386795044880))))) (node (node (node (node (lf 581655) (lf 7600815242275805528080) (lf 8560172046994641551398) (lf 581655)) (node (lf 3288670225) (lf 8855337969871575646252) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 141296774594574) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 76973732970508) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97316511015049) (lf 7600959361861928157208) (lf 9224416980828165046342) (lf 97316511015049)) (node (lf 4094124085) (lf 9297996782744185028662) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967399051466) (lf 1157554857613033508) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 69827243729007) (lf 909805197973864462) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270367) (lf 9150422815860589019164) (lf 270367) (lf 270367)) (node (lf 178126521434181) (lf 9298122895628379537484) (lf 178126521434181) (lf 178126521434181)) (node (lf 1712289) (lf 1126008766681628705) (lf 1712289) (lf 1712289)) (node (lf 3408169) (lf 130849265893398) (lf 3408169) (lf 3408169))) (node (node (lf 129205167055019) (lf 8855392005370522796062) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162629) (lf 1157532865501102088) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441600868396) (lf 74772293795848) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3195245) (lf 1071947978161569818) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1155085) (lf 9298077826646756917264) (lf 91267384623142) (lf 1155085)) (node (lf 1532087) (lf 8855392013067104190508) (lf 1532087) (lf 1532087)) (node (lf 14832804037) (lf 93469293232150) (lf 14832804037) (lf 14832804037)) (node (lf 136354744402100) (lf 891789699952721932) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 47832447000599) (lf 6346391615862070296604) (lf 1071986461069115474) (lf 47832447000599)) (node (lf 16980091053) (lf 9298239977124063477814) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 141298384912422) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 5503107092) (lf 2105597) (lf 2105597))) (node (node (lf 125906229502117) (lf 8043744272225569259548) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457663258823) (lf 8855419053356566134862) (lf 126457663258823) (lf 126457663258823)) (node (lf 16040927463) (lf 141303082745938) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 91267384262678) (lf 3359035) (lf 3359035))) (node (node (lf 103915460059301) (lf 8855220874082240544808) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 1157562552315494408) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 738665113598590984) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3424627) (lf 1044943972181000218) (lf 3424627) (lf 3424627)))) (node (node (node (lf 112161730035853) (lf 7526974227183351070744) (lf 909820591136653354) (lf 112161730035853)) (node (lf 12819292327) (lf 8855274920576303972398) (lf 12819292327) (lf 12819292327)) (node (lf 122060287959238) (lf 137449758998550) (lf 122060287959238) (lf 122060287959238)) (node (lf 1153058409375531192) (lf 882783596853772302) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1270064576834273307) (lf 7379454319987958022172) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819292319) (lf 8043735281518988918842) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 93469293559850) (lf 8523603999) (lf 8523603999)) (node (lf 3293453) (lf 91264968343572) (lf 3293453) (lf 3293453))) (node (node (lf 126456052433063) (lf 6715398556030482104350) (lf 126456052433063) (lf 126456052433063)) (node (lf 110514274869385) (lf 9298140915524447191126) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 1126029660020228204) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457353) (lf 1126007667169984534) (lf 3457353) (lf 3457353))) (node (node (lf 8707709976289488437388) (lf 9371864816135868874792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271330831) (lf 141296640081932) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192058063) (lf 891787500929466376) (lf 132507192058063) (lf 132507192058063)) (node (lf 3506557) (lf 7231871364596804927524) (lf 3506557) (lf 3506557)))) (node (node (node (lf 95668115996815) (lf 7895963151853741735960) (lf 9224281871739832057924) (lf 95668115996815)) (node (lf 16711622809) (lf 8855401021365870575662) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 137449758998554) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663447770) (lf 747675608972312590) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 990895282853224588) (lf 7379481341585722294300) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564833) (lf 9150512912042392404040) (lf 1564833) (lf 1564833)) (node (lf 729121) (lf 1157555959272161348) (lf 729121) (lf 729121)) (node (lf 3244315) (lf 129749620506644) (lf 3244315) (lf 3244315))) (node (node (lf 101716168335497) (lf 7527109338470707314718) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459003467) (lf 88520216551438) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846266603) (lf 639585919380340744) (lf 16846266603) (lf 16846266603)) (node (lf 3227987) (lf 130849266352150) (lf 3227987) (lf 3227987))) (node (node (lf 131403384971407) (lf 9372080988917983051816) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125265038) (lf 1157518572252381198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762097385646) (lf 6051171644292049518604) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 9297843639466133225488) (lf 8707755005684329529380) (lf 9297843639466133225488) (lf 9297843639466133225488))))) (node (node (node (node (lf 22541666230281) (lf 7527046280379342618640) (lf 891803991187963942) (lf 22541666230281)) (node (lf 11879702697) (lf 7600977387255553949740) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 141298384551956) (lf 50033618231379) (lf 50033618231379)) (node (lf 1007699) (lf 738667310205927436) (lf 1007699) (lf 1007699))) (node (node (lf 7674638256168252850312) (lf 9298059816646293913624) (lf 9224444002425929318470) (lf 7674638256168252850312)) (node (lf 4094074909) (lf 7896134305132256542774) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 1125990077601628196) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186097745982) (lf 78073245089806) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319071) (lf 7822320292945868685340) (lf 1319071) (lf 1319071)) (node (lf 125358017413317) (lf 9371927886321861476428) (lf 125358017413317) (lf 125358017413317)) (node (lf 1925351) (lf 111061479604298) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 882795691481792534) (lf 3195179) (lf 3195179))) (node (node (lf 128655344124075) (lf 8855419026968287068190) (lf 128655344124075) (lf 128655344124075)) (node (lf 100344827939109294114897932) (lf 1157536164036034568) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 738665108095582216) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162479) (lf 909820588183601178) (lf 3162479) (lf 3162479)))) (node (node (node (lf 42334217805837) (lf 8855391997673941401616) (lf 1071947978699030566) (lf 42334217805837)) (node (lf 1387141674337476628) (lf 9371909854331165917228) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 48934106587159) (lf 141300532297750) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 1062926485121810444) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210772) (lf 6862900449926877265948) (lf 1126030756914511954) (lf 84628054252200188107210772)) (node (lf 4228341807) (lf 7527172404258653405242) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 1062940782329954342) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 137447140933652) (lf 3219847) (lf 3219847))) (node (node (lf 125356406571173) (lf 9371927859933582409756) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729259987013) (lf 9150666037728258162766) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 137449758998610) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 909820588183601174) (lf 3440961) (lf 3440961))) (node (node (lf 130303739125901) (lf 7822257249148155150376) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 141296639590412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 747672312853348360) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3424633) (lf 1126010965704917018) (lf 3424633) (lf 3424633)))) (node (node (node (lf 3154255887) (lf 8043483061248158040088) (lf 93466407878698) (lf 3154255887)) (node (lf 8120639541) (lf 7896107279136445759534) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 141298653020186) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979451) (lf 1044913185855029262) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 33537051025429) (lf 8043537106642709839900) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 9371909862027747311674) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 1062942981353209898) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 891806189405683732) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241161) (lf 7895990176750040891422) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 9372026971011221946454) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 1126030759531855982) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195211) (lf 1062958370958917654) (lf 3195211) (lf 3195211))) (node (node (lf 61026049810447) (lf 9298086847040151207976) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 1071945231396356108) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191861423) (lf 909801899438981128) (lf 132507191861423) (lf 132507191861423)) (node (lf 3408255) (lf 7305676355290286866468) (lf 3408255) (lf 3408255)))) (node (node (node (lf 113261375897743) (lf 7822194189957278826520) (lf 107760059039812) (lf 113261375897743)) (node (lf 67624193450011) (lf 9298140893534214635566) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 765702107411333156) (lf 16711884953) (lf 16711884953)) (node (lf 1144052309766652090) (lf 7231889366900686536718) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 52228882915351) (lf 9371729701549977747484) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 8855401035659521736776) (lf 1548449) (lf 1548449)) (node (lf 1827033) (lf 909835987185123398) (lf 1827033) (lf 1827033)) (node (lf 3391773) (lf 127551268519956) (lf 3391773) (lf 3391773))) (node (node (lf 6789194545579406164104) (lf 8043618172535514284062) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129207314800843) (lf 17247944737) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 74768535683080) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 127551268519958) (lf 3424597) (lf 3424597))) (node (node (lf 8781505959783715651750) (lf 8855220876281263800364) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448841) (lf 1157533965415399438) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 8707502790911056789516) (lf 62129722695761) (lf 62129722695761)) (node (lf 7379400270195359711248) (lf 909817292601770020) (lf 7379400270195359711248) (lf 7379400270195359711248)))))) (node (node (node (node (node (lf 188425) (lf 7379409277394614468624) (lf 1125990074984054820) (lf 188425)) (node (lf 1450033) (lf 9371765739143089799212) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 1044923633766301710) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 738667307118805004) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82208726765350394861289480) (lf 7527091320773662916632) (lf 909835984299442246) (lf 82208726765350394861289480)) (node (lf 16845873339) (lf 9372080992216517935150) (lf 16845873339) (lf 16845873339)) (node (lf 52232909840411) (lf 1157533966891794468) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672121417788) (lf 882783597793673230) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614550765582) (lf 9371765730346996776988) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 9372026963314640552008) (lf 1450145) (lf 1450145)) (node (lf 1810641) (lf 1157552660871446598) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 93461307146262) (lf 3178789) (lf 3178789))) (node (node (lf 32438747504683) (lf 7600959365160463040542) (lf 32438747504683) (lf 32438747504683)) (node (lf 128657491869899) (lf 738678858701897736) (lf 128657491869899) (lf 128657491869899)) (node (lf 9224444023324234301610) (lf 74772293779464) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440993) (lf 765702099425329178) (lf 3440993) (lf 3440993)))) (node (node (node (lf 110512261177481) (lf 8855220860888101011472) (lf 909818389697478694) (lf 110512261177481)) (node (lf 16174686381) (lf 9298077842039919706156) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 141303082745876) (lf 1744981) (lf 1744981)) (node (lf 16980418773) (lf 7305676342096147333132) (lf 16980418773) (lf 16980418773))) (node (node (lf 46732801187861) (lf 9371909843336049639448) (lf 111058593923146) (lf 46732801187861)) (node (lf 12685107381) (lf 9150548930943806783542) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 1157532867514368038) (lf 8389369941) (lf 8389369941)) (node (lf 1153061708313116862) (lf 1125977980356444174) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 29140078370853) (lf 9298059818845317169180) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839069255) (lf 9372062994310682837068) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 1071967772794011722) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 90167872618518) (lf 3391789) (lf 3391789))) (node (node (lf 33538124849165) (lf 9372026940224896368670) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871749) (lf 1062938031873163272) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 1044909887320178696) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375473) (lf 1125993373518610458) (lf 3375473) (lf 3375473)))) (node (node (node (lf 95118293082253) (lf 9298275985030361579536) (lf 7453376411968333201450) (lf 95118293082253)) (node (lf 1548469) (lf 9372026947921477763116) (lf 1548469) (lf 1548469)) (node (lf 65426781003799) (lf 17247649814) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 78066802130958) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878685320454280) (lf 7895918118056491204636) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341871) (lf 9298077849736501100602) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 1125991177113255974) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 137447140966420) (lf 3449251) (lf 3449251))) (node (node (lf 100617059377319) (lf 6862945487022662680606) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 8855401042256591503444) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 127554154315880) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 891820483057057814) (lf 3178821) (lf 3178821))) (node (node (lf 130303739076749) (lf 7896107275837910876200) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 765700456734605324) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 8560172030501967134728) (lf 62129856700463) (lf 62129856700463)) (node (lf 3187075) (lf 137447141425178) (lf 3187075) (lf 3187075)))) (node (node (node (lf 3154370575) (lf 6420178589958019465240) (lf 1125993373519233066) (lf 3154370575)) (node (lf 12416639145) (lf 7896134300734210031662) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 10805198874) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 78073244631054) (lf 8523833403) (lf 8523833403))) (node (node (lf 85837127663781805736280076) (lf 7527046286976412385308) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 9298239979323086733370) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 1157562554597195818) (lf 14966972575) (lf 14966972575)) (node (lf 3326229) (lf 1126007667169984532) (lf 3326229) (lf 3326229))) (node (node (lf 89464347826477860678565896) (lf 7527091324072197799966) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443769540) (lf 9298276025712291807322) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 6124949611188743929864) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391821) (lf 1044946171204288534) (lf 3391821) (lf 3391821))) (node (node (lf 131403519221931) (lf 9371909852132142661672) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439694991) (lf 88520215674894) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773452463) (lf 74774710206472) (lf 140203773452463) (lf 140203773452463)) (node (lf 6198790635077291409424) (lf 882795692421578788) (lf 6198790635077291409424) (lf 6198790635077291409424))))) (node (node (node (node (lf 319503) (lf 8043492064049366286352) (lf 765703201621360678) (lf 319503)) (node (lf 7583703087) (lf 9297996777246626889772) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 1071945231530573838) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464107210014928) (lf 909804095509020684) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 79724190736521) (lf 9371765728147973521432) (lf 108859570667590) (lf 79724190736521)) (node (lf 138001528610987) (lf 9372026952319524274228) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072629275) (lf 141298250694692) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980598973) (lf 891790797048430606) (lf 16980598973) (lf 16980598973))) (node (node (lf 122058542678175) (lf 7822257242551085383708) (lf 122058542678175) (lf 122058542678175)) (node (lf 1613893) (lf 8855365009061525962828) (lf 1613893) (lf 1613893)) (node (lf 2105561) (lf 1157555959406379078) (lf 2105561) (lf 2105561)) (node (lf 3309861) (lf 5503139862) (lf 3309861) (lf 3309861))) (node (node (lf 163831125229611) (lf 7896134291938117009438) (lf 163831125229611) (lf 163831125229611)) (node (lf 42336231399437) (lf 1157516372826439688) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 882780298318888968) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539297) (lf 882796790993436698) (lf 3539297) (lf 3539297)))) (node (node (node (lf 109962438246537) (lf 7822320286348798918672) (lf 1044926379995054118) (lf 109962438246537)) (node (lf 12550856885) (lf 8855364991469339918380) (lf 12550856885) (lf 12550856885)) (node (lf 12544200349672429731860) (lf 90170758299670) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 138555109966036) (lf 7453376395475658784780) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 30238650343447) (lf 9372026936926361485336) (lf 1062977062656868434) (lf 30238650343447)) (node (lf 12685058221) (lf 9150566945342316298294) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1157536166049300518) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 93461307113492) (lf 1056889) (lf 1056889))) (node (node (lf 160532187676709) (lf 8043708243428550230044) (lf 160532187676709) (lf 160532187676709)) (node (lf 127007486189767) (lf 9150548944137946316878) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876165) (lf 1157562556744679498) (lf 1876165) (lf 1876165)) (node (lf 3359023) (lf 91264968343574) (lf 3359023) (lf 3359023))) (node (node (lf 97318390292645) (lf 7600842277067709333544) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 88519813808136) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 7305649318299359805448) (lf 139104127590573) (lf 139104127590573)) (node (lf 3482023) (lf 1126007667169984538) (lf 3482023) (lf 3482023)))) (node (node (node (lf 94568470151309) (lf 6346382606463792283672) (lf 8781541985277836836906) (lf 94568470151309)) (node (lf 1499191) (lf 9150404811357684154414) (lf 1499191) (lf 1499191)) (node (lf 122060287959238) (lf 130852689133590) (lf 122060287959238) (lf 122060287959238)) (node (lf 13872528070709319761976) (lf 1125977980355641358) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 50031738724379) (lf 9297870667660967264284) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 8855364999165921312826) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 1157533967294447658) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 1044925280483049492) (lf 3178765) (lf 3178765))) (node (node (lf 100067236446375) (lf 7527046288075924013086) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455614661) (lf 9372081013107238862932) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098088) (lf 1071986464491683948) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293509) (lf 1062957271447273494) (lf 3293509) (lf 3293509))) (node (node (lf 8707655931444491223180) (lf 8855355982071061905448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104534031) (lf 891801246301208588) (lf 52232104534031) (lf 52232104534031)) (node (lf 1648379043718479918) (lf 7453376393276635529224) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3416479) (lf 130849803452442) (lf 3416479) (lf 3416479)))) (node (node (node (lf 113810124972175) (lf 8855148807692109463576) (lf 891820486278299716) (lf 113810124972175)) (node (lf 16711622837) (lf 9298086850338686091310) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 141303216979994) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 8707601871202370748430) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120957017759884) (lf 9297933718055750565916) (lf 120957017759884) (lf 120957017759884)) (node (lf 1564861) (lf 9298077857433082495048) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 1157536168062566468) (lf 761945) (lf 761945)) (node (lf 3473689) (lf 111056177938452) (lf 3473689) (lf 3473689))) (node (node (lf 128104447402149) (lf 9150404802561591132190) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 9372081028500401651824) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 630578722541502472) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3359055) (lf 1126010965704917014) (lf 3359055) (lf 3359055))) (node (node (lf 96218744414351) (lf 9372026945722454507560) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 747686058359308302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017710) (lf 1071931486024613896) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 7600743184681767469072) (lf 7453376408669798318116) (lf 7600743184681767469072) (lf 7600743184681767469072))))) (node (node (node (node (lf 581671) (lf 7822176171160722800656) (lf 882796794349125670) (lf 581671)) (node (lf 7583703081) (lf 9150485875051465343020) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 1125988427059118094) (lf 16174948553) (lf 16174948553)) (node (lf 9445818463007429755056) (lf 765688905285713932) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 114908697059465) (lf 7822320290746845429784) (lf 1062958371630317638) (lf 114908697059465)) (node (lf 4094124077) (lf 9298059833138968330294) (lf 4094124077) (lf 4094124077)) (node (lf 122060556427466) (lf 1071946882073083940) (lf 122060556427466) (lf 122060556427466)) (node (lf 69826975227999) (lf 1044913185855520782) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270365) (lf 9297996768450533867548) (lf 270365) (lf 270365)) (node (lf 178126521466949) (lf 9371909871923351961676) (lf 178126521466949) (lf 178126521466949)) (node (lf 9445732885817342951584) (lf 1126008769299300422) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424553) (lf 7919058966) (lf 3424553) (lf 3424553))) (node (node (lf 102266259734699) (lf 8043744273325080887326) (lf 102266259734699) (lf 102266259734699)) (node (lf 59929625468997) (lf 891801246032773128) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639371844329504812) (lf 1062924286098063368) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3244397) (lf 91267384262682) (lf 3244397) (lf 3244397)))) (node (node (node (lf 24740957921293) (lf 9371864802941729341456) (lf 1125991174495682598) (lf 24740957921293)) (node (lf 12483739828) (lf 8043744281021662281772) (lf 12483739828) (lf 12483739828)) (node (lf 120960776315076) (lf 93467145748502) (lf 120960776315076) (lf 120960776315076)) (node (lf 138553767657652) (lf 909804096046317580) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 3691241495) (lf 6420178592157042720796) (lf 129750291808338) (lf 3691241495)) (node (lf 16980091037) (lf 9372026953419035902006) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 1044926379994693665) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 127550328324116) (lf 2105593) (lf 2105593))) (node (node (lf 98967590600869) (lf 8855419025868775440412) (lf 98967590600869) (lf 98967590600869)) (node (lf 126458200129735) (lf 9150566958536455831630) (lf 126458200129735) (lf 126458200129735)) (node (lf 15638257863) (lf 130852689133650) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1125991174495322134) (lf 3350935) (lf 3350935))) (node (node (lf 95119232770189) (lf 7896026211044618059816) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 725157614727577612) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 7231871349203642138632) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3252619) (lf 108859570569242) (lf 3252619) (lf 3252619)))) (node (node (node (lf 918828892453732493) (lf 7600761203478323494936) (lf 1044928579018309674) (lf 918828892453732493)) (node (lf 104465954168998) (lf 9297996778346138517550) (lf 104465954168998) (lf 104465954168998)) (node (lf 14899929286) (lf 141304022384662) (lf 14899929286) (lf 14899929286)) (node (lf 2056315) (lf 891790796242731022) (lf 2056315) (lf 2056315))) (node (node (lf 1270064576834289691) (lf 7600815248872875294748) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325175) (lf 8855392020763685584954) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 141298653347882) (lf 14967070935) (lf 14967070935)) (node (lf 3326221) (lf 1044926379994693652) (lf 3326221) (lf 3326221))) (node (node (lf 1384489) (lf 6862972508620426952734) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 9371927891819419615318) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 1157562559026380908) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490121) (lf 909835981346619414) (lf 3490121) (lf 3490121))) (node (node (lf 1433647) (lf 7896134297435675148328) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 1157552656979132428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 9224263824355973709832) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539325) (lf 7305658340891777351716) (lf 3539325) (lf 3539325)))) (node (node (node (lf 113260302041231) (lf 8855193843688383250456) (lf 1044942872669470788) (lf 113260302041231)) (node (lf 1531963) (lf 9150548926545760272430) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 141304022384666) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663447738) (lf 8707610878401625505806) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1302559) (lf 7600842270470639566876) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 9371873840927309676616) (lf 2105535) (lf 2105535)) (node (lf 1056849) (lf 141300398473284) (lf 1056849) (lf 1056849)) (node (lf 3277083) (lf 130849266352148) (lf 3277083) (lf 3277083))) (node (node (lf 128104447402121) (lf 7600896314765679738910) (lf 128104447402121) (lf 128104447402121)) (node (lf 181425459019851) (lf 10805583892) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906726091) (lf 639585921796259848) (lf 15906726091) (lf 15906726091)) (node (lf 3277139) (lf 7919517718) (lf 3277139) (lf 3277139))) (node (node (lf 105015105872015) (lf 7527055302971760164908) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465225) (lf 882794047180668942) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 6272532573176966791180) (lf 1974385) (lf 1974385)) (node (lf 5829873768000938803216) (lf 8781541981979301953572) (lf 5829873768000938803216) (lf 5829873768000938803216))))) (node (node (node (node (lf 40133852274697) (lf 9371720687753653223440) (lf 8560181054193896308774) (lf 40133852274697)) (node (lf 11879702673) (lf 7896125292435443646508) (lf 11879702673) (lf 11879702673)) (node (lf 5839167571) (lf 141300532297748) (lf 5839167571) (lf 5839167571)) (node (lf 203417839386706) (lf 7305658327697637818380) (lf 203417839386706) (lf 203417839386706))) (node (node (lf 7674638256168252833928) (lf 9371864807339775852568) (lf 1126008766682021958) (lf 7674638256168252833928)) (node (lf 8389107765) (lf 9150512902146787754038) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 1157562554194542628) (lf 6241869909) (lf 6241869909)) (node (lf 140204578824415) (lf 1125977980356149262) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319069) (lf 7896107269240841109532) (lf 1319069) (lf 1319069)) (node (lf 125358554284229) (lf 9150666036628746534988) (lf 125358554284229) (lf 125358554284229)) (node (lf 15705358564) (lf 141300800831562) (lf 15705358564) (lf 15705358564)) (node (lf 3244331) (lf 909817289648668694) (lf 3244331) (lf 3244331))) (node (node (lf 1417261) (lf 9150566932148176764958) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 88519813513224) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 765686706262458376) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211631) (lf 93463991631898) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1206988891270283277) (lf 9298113855443775946768) (lf 1125991174495977510) (lf 1206988891270283277)) (node (lf 11363464596172608667668) (lf 8855419034664868462636) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 52232641470535) (lf 111061479538710) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827109511255) (lf 76973733462028) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107210760) (lf 7379409283991684235292) (lf 1126029657402949740) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 8043681238323460374586) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 1157554857747251238) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 91262015455252) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 9372026939125384740892) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9298239990318203011150) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 141304022384722) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 93463991631894) (lf 3473729) (lf 3473729))) (node (node (lf 97318390243469) (lf 8043618178033072422952) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 141296639623180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007367613317292) (lf 765686708946944008) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3449251) (lf 127550328815642) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5301739535) (lf 8855139800492854706200) (lf 1125993373518938154) (lf 5301739535)) (node (lf 3825541145) (lf 8855337970971087274030) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 107762944606234) (lf 5973401625) (lf 5973401625)) (node (lf 8389615707) (lf 78073244598286) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069845) (lf 9297915703657241051164) (lf 51129237069845) (lf 51129237069845)) (node (lf 516157) (lf 8855419042361449857082) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 1157554858015686698) (lf 14967038159) (lf 14967038159)) (node (lf 3490065) (lf 93463991631892) (lf 3490065) (lf 3490065))) (node (node (lf 57727649128485) (lf 8043564129339985739806) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035269) (lf 9298276023513268551766) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 1157562559160598638) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244363) (lf 1071965570347876374) (lf 3244363) (lf 3244363))) (node (node (lf 61026049777679) (lf 9298113868637915480104) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 1157555955514064908) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485263) (lf 9224281838754483224584) (lf 140203773485263) (lf 140203773485263)) (node (lf 3441023) (lf 7453250307880231714852) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1187857) (lf 9371720692151699734552) (lf 1126007667170099268) (lf 1187857)) (node (lf 67623924883483) (lf 9371927869829187059758) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 1157518573728776228) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 765690007481827342) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870927) (lf 6862999529118679597084) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105533) (lf 9150548940839411433544) (lf 2105533) (lf 2105533)) (node (lf 1827025) (lf 1157536168196784198) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 129750291808276) (lf 3473693) (lf 3473693))) (node (node (lf 8560118009301034123428) (lf 8855274911780210950174) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1053962173398221003) (lf 137449759055994) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040943787) (lf 738665108095533064) (lf 16040943787) (lf 16040943787)) (node (lf 3539285) (lf 129750291808278) (lf 3539285) (lf 3539285))) (node (node (lf 8781442908838841073806) (lf 9297942734051098345516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965261) (lf 909815644944941070) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695729) (lf 639588120819515404) (lf 62129722695729) (lf 62129722695729)) (node (lf 8043483056850111528976) (lf 1044925280483426340) (lf 8043483056850111528976) (lf 8043483056850111528976)))))) (node (node (node (node (node (lf 319497) (lf 7526983229984559317008) (lf 1044925281423130660) (lf 319497)) (node (lf 3288719405) (lf 7379535393577343860780) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 1157552657113350158) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107241) (lf 747674506507763724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 82209907429036952849072140) (lf 7896026202248525037592) (lf 1044943972181098566) (lf 82209907429036952849072140)) (node (lf 138001394393259) (lf 8043618184630142189620) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694859) (lf 909817295487451172) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025498287898684) (lf 8560172033800502018062) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 122608365592719) (lf 7379535384781250838556) (lf 122608365592719) (lf 122608365592719)) (node (lf 2105521) (lf 9298276015816687157320) (lf 2105521) (lf 2105521)) (node (lf 2105565) (lf 1062958374515998790) (lf 2105565) (lf 2105565)) (node (lf 3195173) (lf 107756703137814) (lf 3195173) (lf 3195173))) (node (node (lf 1342104577880981547) (lf 8043681222930297585694) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 1157515273314795528) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1044909887320129544) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 891802890870751258) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110512261243017) (lf 9371765723749927010320) (lf 8781559997477323096102) (lf 110512261243017)) (node (lf 11879653521) (lf 9371864818334892130348) (lf 11879653521) (lf 11879653521)) (node (lf 46734814781461) (lf 17247944724) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980418741) (lf 765688907970199564) (lf 16980418741) (lf 16980418741))) (node (node (lf 1243039678521868309) (lf 8855419023669752184856) (lf 1126010965704982602) (lf 1243039678521868309)) (node (lf 12685107373) (lf 9298122883533751631926) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 891803996489564198) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 1745010708) (lf 2105473) (lf 2105473))) (node (node (lf 1315079681447624741) (lf 9371846795140289593372) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5839118407) (lf 9372081008709192351820) (lf 5839118407) (lf 5839118407)) (node (lf 1941733) (lf 1157555959674814538) (lf 1941733) (lf 1941733)) (node (lf 3457325) (lf 1125990074983677974) (lf 3457325) (lf 3457325))) (node (node (lf 59926403915789) (lf 7527046293573482151976) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 1157554855733985288) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 1071931485487054856) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408241) (lf 909834881834975258) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112710479126669) (lf 9372062961325334003728) (lf 891806190211219498) (lf 112710479126669)) (node (lf 1482917) (lf 9372080991117006307372) (lf 1482917) (lf 1482917)) (node (lf 65427317907479) (lf 127554154201110) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 78067070566414) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320454280) (lf 8043492070646436053020) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341855) (lf 9371864826031473524794) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 1157562554328760358) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 747687700647411732) (lf 3482023) (lf 3482023))) (node (node (lf 127005338443943) (lf 7895963155152276619294) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877828) (lf 8855419056655101018196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 141302814392424) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 909834881834975254) (lf 3195205) (lf 3195205))) (node (node (lf 130304812884109) (lf 8855337967672552390696) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556295) (lf 1157518572118163468) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 8707745983091911983112) (lf 69826438094895) (lf 69826438094895)) (node (lf 3219847) (lf 127551268519962) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5301854223) (lf 6862900447727854010392) (lf 7453376426261984362564) (lf 5301854223)) (node (lf 12416639129) (lf 8043708253324154880046) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 17247649818) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 1125977980355690510) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736230924) (lf 7822194192156302082076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 9298276008120105762874) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 891820489163980868) (lf 17114587295) (lf 17114587295)) (node (lf 3375385) (lf 108857154650132) (lf 3375385) (lf 3375385))) (node (node (lf 97318121824421) (lf 7896026205547059920926) (lf 97318121824421) (lf 97318121824421)) (node (lf 7969930299079227113608) (lf 9372063002007264231514) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 7231754255613330292744) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457357) (lf 1062960569982205974) (lf 3457357) (lf 3457357))) (node (node (lf 97318524477583) (lf 9298140890235679752232) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717199) (lf 141296773840910) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407143362735) (lf 1125974681821265928) (lf 131407143362735) (lf 131407143362735)) (node (lf 6346364587667236257808) (lf 8560172045895129923620) (lf 6346364587667236257808) (lf 6346364587667236257808))))) (node (node (node (node (lf 581647) (lf 9371657637358869921808) (lf 765703204037279782) (lf 581647)) (node (lf 3288702993) (lf 9371783753541599313964) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 1157555955648282638) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107210014896) (lf 76971317051404) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 97316511015053) (lf 7379535382582227583000) (lf 1126008766681727046) (lf 97316511015053)) (node (lf 16845856939) (lf 9372080995515052818484) (lf 16845856939) (lf 16845856939)) (node (lf 138003542139083) (lf 1044925284308811812) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 891790799464349710) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581619609742) (lf 8043618171436002656284) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1459212463857270853) (lf 9298086866831360507980) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 108862456643654) (lf 1777825) (lf 1777825)) (node (lf 3326245) (lf 127550328356886) (lf 3326245) (lf 3326245))) (node (node (lf 102816082665643) (lf 8043708244528061857822) (lf 102816082665643) (lf 102816082665643)) (node (lf 59929625469003) (lf 765700456466169864) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792233005) (lf 891787497707847688) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211625) (lf 91264968343578) (lf 3211625) (lf 3211625)))) (node (node (node (lf 109962438312073) (lf 8043681215233716191248) (lf 1062940778772971558) (lf 109962438312073)) (node (lf 1499317) (lf 9298086849239174463532) (lf 1499317) (lf 1499317)) (node (lf 12544200349672429617172) (lf 141298250317846) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 138555109966004) (lf 891789697536802828) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 47830836387863) (lf 9372080980121890029592) (lf 127551268520018) (lf 47830836387863)) (node (lf 16980091061) (lf 9298140897932261146678) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 91264968343585) (lf 14832853205) (lf 14832853205)) (node (lf 1056881) (lf 108856348950548) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 8043735265026314502172) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023109831) (lf 9298122896727891165262) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876133) (lf 127554154201170) (lf 1876133) (lf 1876133)) (node (lf 3391797) (lf 1044926379994693654) (lf 3391797) (lf 3391797))) (node (node (lf 97318390292621) (lf 7822203205952626606120) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 141296371941384) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 738665111182671880) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506545) (lf 909835981346619418) (lf 3506545) (lf 3506545)))) (node (node (node (lf 112160656195725) (lf 6862891440528599253016) (lf 891806192627138602) (lf 112160656195725)) (node (lf 65424633159703) (lf 9371765740242601426990) (lf 65424633159703) (lf 65424633159703)) (node (lf 14899937495) (lf 10805493782) (lf 14899937495) (lf 14899937495)) (node (lf 16712016089) (lf 78067070582798) (lf 16712016089) (lf 16712016089))) (node (node (lf 50031738740763) (lf 9371657643955939688476) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 9298086856935755857978) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 909820594022334506) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 90167872618516) (lf 3244301) (lf 3244301))) (node (node (lf 126455515512999) (lf 8043555122140730982430) (lf 126455515512999) (lf 126455515512999)) (node (lf 119310502125765) (lf 8855419057754612645974) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551554600) (lf 1157555961956515948) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342661) (lf 1071964470836232214) (lf 3342661) (lf 3342661))) (node (node (lf 8707709976289488486540) (lf 9150503887250951602216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197556239) (lf 909815644810723340) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090799) (lf 891787498513547272) (lf 132507192090799) (lf 132507192090799)) (node (lf 3441021) (lf 1126030756914511898) (lf 3441021) (lf 3441021)))) (node (node (node (lf 113811198713999) (lf 9371657641756916432920) (lf 909834882371895364) (lf 113811198713999)) (node (lf 12416524441) (lf 9371873826633658515502) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 10805493786) (lf 14564384921) (lf 14564384921)) (node (lf 140204578660539) (lf 738668412133474318) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120958896832669) (lf 9371720694350722990108) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564857) (lf 9371864833728054919240) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 1157552660737228868) (lf 761937) (lf 761937)) (node (lf 3490073) (lf 111058593857556) (lf 3490073) (lf 3490073))) (node (node (lf 97318121824393) (lf 9371765731446508404766) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290627659) (lf 9372081032898448162936) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052578913616040) (lf 639585915353808904) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457359) (lf 127550328815638) (lf 3457359) (lf 3457359))) (node (node (lf 131403384971431) (lf 9298275998224501112872) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 1157516373229092878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 1125974681821560840) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 7822104113566684741648) (lf 891802891676336164) (lf 7822104113566684741648) (lf 7822104113566684741648))))) (node (node (node (node (lf 1122313) (lf 7895963147455695224848) (lf 9224254833649393369126) (lf 1122313)) (node (lf 7583703057) (lf 9298059827641410191404) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 1157562552718147598) (lf 14027399313) (lf 14027399313)) (node (lf 1007735) (lf 76971317084172) (lf 1007735) (lf 1007735))) (node (node (lf 97316510998665) (lf 7896107267041817853976) (lf 9224434995226674561094) (lf 97316510998665)) (node (lf 4094124061) (lf 9371846809433940754486) (lf 4094124061) (lf 4094124061)) (node (lf 137453853442267) (lf 1157555957124677668) (lf 137453853442267) (lf 137453853442267)) (node (lf 115457138711704186634747998) (lf 1062927584633438222) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270361) (lf 9371783744745506291740) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 8855419052257054507084) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1126008767151816774) (lf 1892581) (lf 1892581)) (node (lf 3457321) (lf 137447140966422) (lf 3457321) (lf 3457321))) (node (node (lf 128654538801323) (lf 8855401012569777553438) (lf 128654538801323) (lf 128654538801323)) (node (lf 59928551661581) (lf 1157533965012746248) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441399271468) (lf 74774709714952) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3309933) (lf 1125991174495322138) (lf 3309933) (lf 3309933)))) (node (node (node (lf 42333143965709) (lf 7822347307946563190800) (lf 1044926380934758438) (lf 42333143965709)) (node (lf 1482805) (lf 8855401020266358947884) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 107762944606230) (lf 1761367) (lf 1761367)) (node (lf 1135043460841767092) (lf 909804098462236684) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 47832447049751) (lf 6641539521041959993372) (lf 1126029657402867794) (lf 47832447049751)) (node (lf 9298010295745849426076) (lf 9372062982216054931510) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832804045) (lf 1044926383820439590) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 129749620015124) (lf 2105585) (lf 2105585))) (node (node (lf 125355869667493) (lf 9150566931048665137180) (lf 125355869667493) (lf 125355869667493)) (node (lf 126458200178887) (lf 9298140911126400680014) (lf 126458200178887) (lf 126458200178887)) (node (lf 15638257831) (lf 141303216980050) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 882798990016725014) (lf 3375425) (lf 3375425))) (node (node (lf 130303739125925) (lf 8043600163634562908200) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 88520081440780) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855504637150434525356) (lf 747672310437429256) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3375481) (lf 111056177938458) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1171471) (lf 7822122132363240767512) (lf 1062942977796227114) (lf 1171471)) (node (lf 3825639465) (lf 9371783754641110941742) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 141298250317850) (lf 1777753) (lf 1777753)) (node (lf 8523849851) (lf 909805195020648462) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 7822176177757792567324) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 8043744288718243676218) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 1044928582843695146) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 91267384262676) (lf 3408145) (lf 3408145))) (node (node (lf 22542605918217) (lf 7379481342685233922078) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 9150666042126304673878) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915977) (lf 130852689199214) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539273) (lf 108857154650134) (lf 3539273) (lf 3539273))) (node (node (lf 25841409253391) (lf 8855364989270316662824) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1062938032141598732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 909801897023062024) (lf 140203907735759) (lf 140203907735759)) (node (lf 3359103) (lf 747687703600218148) (lf 3359103) (lf 3359103)))) (node (node (node (lf 113261375783055) (lf 6641602569237720039448) (lf 1062957271447388228) (lf 113261375783055)) (node (lf 33539064422427) (lf 9371909855430677545006) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885001) (lf 747687708901818404) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663316666) (lf 747675611388231694) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 17044242358287) (lf 8043564128240474112028) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 8855392028460266979400) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 1126007669787672644) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293467) (lf 7919517716) (lf 3293467) (lf 3293467))) (node (node (lf 101716168319113) (lf 7822257243650597011486) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416455883) (lf 141300800765985) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726059) (lf 9224011622776840503304) (lf 15906726059) (lf 15906726059)) (node (lf 3293523) (lf 137447141425174) (lf 3293523) (lf 3293523))) (node (node (lf 131403384938639) (lf 7600842279266732589100) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965263) (lf 1157532865903755278) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 7231763265011608305676) (lf 62129856946281) (lf 62129856946281)) (node (lf 6198808649475800924176) (lf 891802894092255268) (lf 6198808649475800924176) (lf 6198808649475800924176))))) (node (node (node (node (lf 40134926016521) (lf 7379481334988652527632) (lf 8781541983078813581350) (lf 40134926016521)) (node (lf 16174686383) (lf 8043699245025388494892) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 111061479538708) (lf 6107603027) (lf 6107603027)) (node (lf 16980582613) (lf 747674509460684812) (lf 16980582613) (lf 16980582613))) (node (node (lf 29139004497941) (lf 8855364980474223640600) (lf 1044946171204354122) (lf 29139004497941)) (node (lf 4094009373) (lf 9371873831031705026614) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 765703206922960934) (lf 6241869901) (lf 6241869901)) (node (lf 140204578824383) (lf 1044913186795225102) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319065) (lf 8043681221830785957916) (lf 1319065) (lf 1319065)) (node (lf 125358554316997) (lf 9298239989218691383372) (lf 125358554316997) (lf 125358554316997)) (node (lf 15906709733) (lf 1044946175029739594) (lf 15906709733) (lf 15906709733)) (node (lf 3260715) (lf 90165456699414) (lf 3260715) (lf 3260715))) (node (node (lf 24741897609229) (lf 9298140884738121613342) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 1044909887320236040) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 882780298318921736) (lf 139104127639725) (lf 139104127639725)) (node (lf 3285391) (lf 1044928579017981978) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1207006483456327693) (lf 9371909838938003128336) (lf 7305793452179133595690) (lf 1207006483456327693)) (node (lf 12416622757) (lf 9371927868729675431980) (lf 12416622757) (lf 12416622757)) (node (lf 52232641470487) (lf 5503197206) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511223) (lf 1125976880844521484) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107194376) (lf 7526983236581629083676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341883) (lf 8855337977568157040698) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 1071947981584711718) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 93461307146260) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 9372062967922403770396) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 9298276019115222040654) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071984270166769830) (lf 1157554862176436328) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3506497) (lf 1044928579017981974) (lf 3506497) (lf 3506497))) (node (node (lf 130304007577741) (lf 9297996775047603634216) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 1157515273583230988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 765686711362863112) (lf 1957999) (lf 1957999)) (node (lf 3473785) (lf 129749620506650) (lf 3473785) (lf 3473785)))) (node (node (node (lf 25840603766799) (lf 9297861658262689251352) (lf 1044928579958013994) (lf 25840603766799)) (node (lf 8120639529) (lf 9371846805035894243374) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 141300398063642) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 1125977980355657742) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025421) (lf 9371702679952213475356) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 9150566947541339553850) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 1071950180607967274) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 93466407550996) (lf 3522833) (lf 3522833))) (node (node (lf 57728185999397) (lf 8855220868584682405918) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 9372062999808240975958) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 137449758998646) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260747) (lf 108859570569238) (lf 3260747) (lf 3260747))) (node (node (lf 91277957943850287122137102) (lf 8855401018067335692328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 141296640376844) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773485231) (lf 1044909887320637448) (lf 140203773485231) (lf 140203773485231)) (node (lf 3506559) (lf 765702102109732900) (lf 3506559) (lf 3506559)))) (node (node (node (lf 26939175854089) (lf 7379481339386699038744) (lf 1062957272118689860) (lf 26939175854089)) (node (lf 11585104751533025091626) (lf 9298239972726016966702) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 51133398278171) (lf 882795697723179044) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227553884) (lf 8707628892800135020558) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 52228882915343) (lf 8043591149838238384156) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 9371909869724328706120) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 108862456348742) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 137447141720084) (lf 3490077) (lf 3490077))) (node (node (lf 8560118009301034123400) (lf 9150422816960100646942) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119860593524939) (lf 725157614459142152) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846250187) (lf 747672307484491784) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 130849803452438) (lf 3318163) (lf 3318163))) (node (node (lf 8781505959783715651726) (lf 9371729710346070769708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448785) (lf 1157536164438687758) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991999184944) (lf 76967290503180) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 9371648630159615164432) (lf 1062939679261343780) (lf 9371648630159615164432) (lf 9371648630159615164432)))))) (node (node (node (node (node (lf 581641) (lf 7600770206279531741200) (lf 9224416962136467374116) (lf 581641)) (node (lf 3288719401) (lf 7527109346167288709164) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 1062938032275816462) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107185) (lf 765688905285681164) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 82209907429036952849072136) (lf 8855256894083166552088) (lf 1062958370959016006) (lf 82209907429036952849072136)) (node (lf 12819325099) (lf 8855355988668131672116) (lf 12819325099) (lf 12819325099)) (node (lf 50033349713947) (lf 1157536165915082788) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599021) (lf 8781532962685419290638) (lf 16980599021) (lf 16980599021))) (node (node (lf 104464343359630) (lf 7527109337371195686940) (lf 104464343359630) (lf 104464343359630)) (node (lf 2105505) (lf 9372062992111659581512) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 1157554859894734918) (lf 1810593) (lf 1810593)) (node (lf 3227941) (lf 108856348983318) (lf 3227941) (lf 3227941))) (node (node (lf 163830319906859) (lf 8043699237328807100446) (lf 163830319906859) (lf 163830319906859)) (node (lf 59928820162635) (lf 747672307484598280) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 74768535699464) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490145) (lf 90165456699418) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92369178460297) (lf 8043618164838932889616) (lf 909818392113397798) (lf 92369178460297)) (node (lf 16174686377) (lf 7896134299634698403884) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 137449758998548) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980287669) (lf 882782498282045452) (lf 16980287669) (lf 16980287669))) (node (node (lf 1243039680132513813) (lf 9371927857734559154200) (lf 1062960570653573194) (lf 1243039680132513813)) (node (lf 12685107357) (lf 9371909859828724056118) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 1157533967026012198) (lf 8389369933) (lf 8389369933)) (node (lf 1056895) (lf 90162369576980) (lf 1056895) (lf 1056895))) (node (node (lf 160531650773029) (lf 8043699236229295472668) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762757857351) (lf 8043744299713359953998) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906676933) (lf 111061479899210) (lf 15906676933) (lf 15906676933)) (node (lf 3506477) (lf 765703198936973334) (lf 3506477) (lf 3506477))) (node (node (lf 90673421238059478307651596) (lf 8043555127638289121320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849485) (lf 1071945231127920648) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 74774709747720) (lf 132507057627309) (lf 132507057627309)) (node (lf 3441009) (lf 107757643005978) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112711552868493) (lf 9372080975723843518480) (lf 8560181056392919564330) (lf 112711552868493)) (node (lf 12416622757) (lf 7600878309163263246382) (lf 12416622757) (lf 12416622757)) (node (lf 65426780905495) (lf 141302814277654) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259417144) (lf 747675606019375118) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 32437673631771) (lf 8855148809891132719132) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 7896134307331279798330) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 1157532867782803498) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 891802890870751252) (lf 3514795) (lf 3514795))) (node (node (lf 127005875314855) (lf 8043537107742221467678) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 9298239993616737894484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 1126027460996972648) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 107757643005974) (lf 3227973) (lf 3227973))) (node (node (lf 6936768500368374268044) (lf 9298059825442386935848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 43435743043599) (lf 882794047046451212) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253582) (lf 8781532959386884407304) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3375485) (lf 1126027458379579418) (lf 3375485) (lf 3375485)))) (node (node (node (lf 43433863667727) (lf 7526983234382605828120) (lf 891820483862380612) (lf 43433863667727)) (node (lf 16711622839) (lf 8855364992568851546158) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 141302814277658) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140459) (lf 6272631653468280750094) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 121508719730829) (lf 8043555121041219354652) (lf 121508719730829) (lf 121508719730829)) (node (lf 1056825) (lf 9372062984415078187066) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 1157533969039278148) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 108859570569236) (lf 3408153) (lf 3408153))) (node (node (lf 101716168335525) (lf 8043600158137004769310) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 9298276037806919712880) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 7305541231908302716936) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490125) (lf 1071967769371164694) (lf 3490125) (lf 3490125))) (node (node (lf 131403519221903) (lf 9371927866530652176424) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 738678859104550926) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773255855) (lf 1044909888260341768) (lf 140203773255855) (lf 140203773255855)) (node (lf 7379382255796850196496) (lf 882795694837497892) (lf 7379382255796850196496) (lf 7379382255796850196496))))) (node (node (node (node (lf 319511) (lf 7379454313390888255504) (lf 882796791933206566) (lf 319511)) (node (lf 7583703085) (lf 7527172396562072010796) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 88520216461326) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107209818288) (lf 1044912086343401484) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 114908697059469) (lf 8043618169236979400728) (lf 1044943973120802886) (lf 114908697059469)) (node (lf 1126004373065261226) (lf 8043618185729653817398) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 138003676356811) (lf 1157552658589745188) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 909805195557945358) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 8855274910680699322396) (lf 1318945) (lf 1318945)) (node (lf 178125984563269) (lf 8855392030659290234956) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105553) (lf 141300532691014) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 129749620047894) (lf 3211559) (lf 3211559))) (node (node (lf 129205167038635) (lf 8043735266125826129950) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551710733) (lf 882794046778015752) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441600868428) (lf 909801896485765128) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3178861) (lf 1062940778772611098) (lf 3178861) (lf 3178861)))) (node (node (node (lf 900812294652559497) (lf 9150485859658302554128) (lf 1071947978161930278) (lf 900812294652559497)) (node (lf 1532085) (lf 9371873825534146887724) (lf 1532085) (lf 1532085)) (node (lf 14564368581) (lf 91270269943830) (lf 14564368581) (lf 14564368581)) (node (lf 138555109834932) (lf 8707754992490189996044) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 3691192343) (lf 6198817663272125448220) (lf 1126027458379579474) (lf 3691192343)) (node (lf 12684992669) (lf 9371927874227233570870) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 91270270304294) (lf 14832853197) (lf 14832853197)) (node (lf 2105599) (lf 111055640641556) (lf 2105599) (lf 2105599))) (node (node (lf 125905692598437) (lf 8855392004271011168284) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661570236615) (lf 9371909873022863589454) (lf 117661570236615) (lf 117661570236615)) (node (lf 15369543845) (lf 141302814277714) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 1062940778772611094) (lf 3424565) (lf 3424565))) (node (node (lf 130304007577771) (lf 7895990182247599030312) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 1125988426656464904) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 8560027915313891016712) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539313) (lf 108857154650138) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112161729937549) (lf 7379400274593406222360) (lf 909820588720734250) (lf 112161729937549)) (node (lf 12416639143) (lf 8043618181331607306286) (lf 12416639143) (lf 12416639143)) (node (lf 14497276102) (lf 17247944726) (lf 14497276102) (lf 14497276102)) (node (lf 16711884985) (lf 738668406630432782) (lf 16711884985) (lf 16711884985))) (node (node (lf 1270064574955225115) (lf 6862945485923151052828) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819292335) (lf 9371873833230728282170) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 1157536166317735978) (lf 6375989279) (lf 6375989279)) (node (lf 3260685) (lf 909818389160312852) (lf 3260685) (lf 3260685))) (node (node (lf 126456052383911) (lf 9371720695450234617886) (lf 126456052383911) (lf 126456052383911)) (node (lf 128106595147973) (lf 9150566962934502342742) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 141303082827884) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3211591) (lf 107760058925078) (lf 3211591) (lf 3211591))) (node (node (lf 8707709974640019669132) (lf 9298077839840896450600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 1157536164304470028) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735783) (lf 8707754990291166740488) (lf 140203907735783) (lf 140203907735783)) (node (lf 3473789) (lf 137447141720090) (lf 3473789) (lf 3473789)))) (node (node (node (lf 113811198828687) (lf 6715371531134182948888) (lf 909834884787814468) (lf 113811198828687)) (node (lf 16711622825) (lf 8855392014166615818286) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 17247944730) (lf 14564368585) (lf 14564368585)) (node (lf 138004481663163) (lf 7305658328797149446158) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 990895282853224588) (lf 6862972507520915324956) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 8855365006862502707272) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 1157554859760517188) (lf 1056857) (lf 1056857)) (node (lf 3522841) (lf 127550328815636) (lf 3522841) (lf 3522841))) (node (node (lf 128104984289447) (lf 7379535385880762466334) (lf 128104984289447) (lf 128104984289447)) (node (lf 181424653697099) (lf 88520082333708) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040960235) (lf 7305550239107557474312) (lf 16040960235) (lf 16040960235)) (node (lf 3162451) (lf 129749620506646) (lf 3162451) (lf 3162451))) (node (node (lf 105015105904783) (lf 9372062974519473537064) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297806) (lf 765700456868823054) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762365821102) (lf 639588114377064460) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 7895891089861657165840) (lf 8560181053094384680996) (lf 7895891089861657165840) (lf 7895891089861657165840))))) (node (node (node (node (lf 1677860873) (lf 9297915697060171284496) (lf 7453376409769309945894) (lf 1677860873)) (node (lf 11879702701) (lf 9371846803936382615596) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 91270269943828) (lf 16174948497) (lf 16174948497)) (node (lf 974931) (lf 7305649320498383061004) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252850316) (lf 8855337958876459368472) (lf 1071965570885075014) (lf 7674638256168252850316)) (node (lf 8389107771) (lf 9371864823832450269238) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967399051466) (lf 141298250989604) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 115457138711704186634616894) (lf 1071934784022396942) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270353) (lf 7600959364060951412764) (lf 270353) (lf 270353)) (node (lf 125907840344261) (lf 9298140910026889052236) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 1157562556476244038) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 747687700647411734) (lf 3162411) (lf 3162411))) (node (node (lf 128655344107691) (lf 9371909846634584522782) (lf 128655344107691) (lf 128655344107691)) (node (lf 100344827939109294114947084) (lf 909815644542287880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 1125974681820774408) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342701) (lf 891806189405683738) (lf 3342701) (lf 3342701)))) (node (node (node (lf 42334217707533) (lf 7896161305839299887120) (lf 1062940779444273190) (lf 42334217707533)) (node (lf 33538661720085) (lf 9298122878036193493036) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 108862456250390) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523817079) (lf 1044912086343893004) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 6715326497336932417564) (lf 130849803452498) (lf 13745439023113)) (node (lf 4228341815) (lf 9372080996614564446262) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 1157552658723962918) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 7919026196) (lf 3187075) (lf 3187075))) (node (node (lf 125356406538405) (lf 9298140883638609985564) (lf 125356406538405) (lf 125356406538405)) (node (lf 1646665) (lf 9371927887421373104206) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 17247944786) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 891806189405683734) (lf 3408193) (lf 3408193))) (node (node (lf 103915460059277) (lf 9371765736944066543656) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132676) (lf 88520081457164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 8707610875103090622472) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3408249) (lf 111058593857562) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2080514063) (lf 7895909108658213191704) (lf 1071950177185185834) (lf 2080514063)) (node (lf 3825639449) (lf 7600959373956556062766) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 141298384551962) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979483) (lf 78070828679182) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15944730714125) (lf 7895963154052764991516) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 9298122885732774887482) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 1157552658992398378) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 1125991174495322132) (lf 3440913) (lf 3440913))) (node (node (lf 57727112241189) (lf 7600842271570151194654) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 9298239994716249522262) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608430249) (lf 141303217045614) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162443) (lf 1044943972181000214) (lf 3162443) (lf 3162443))) (node (node (lf 61026049810471) (lf 9150512894450206359592) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300615) (lf 1157554856002420748) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735727) (lf 8781559980984648679432) (lf 140203907735727) (lf 140203907735727)) (node (lf 3383707) (lf 747687706016137252) (lf 3383707) (lf 3383707)))) (node (node (node (lf 927837191354318991) (lf 7527046284777389129752) (lf 1071964470836346948) (lf 927837191354318991)) (node (lf 34638576050203) (lf 8855419035764380090414) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564270233) (lf 1157516374705487908) (lf 14564270233) (lf 14564270233)) (node (lf 1135045110511911098) (lf 9224119712466432475150) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 34636696870935) (lf 8855220867485170778140) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 9298113886230101524552) (lf 1548465) (lf 1548465)) (node (lf 1827037) (lf 1157562556342026308) (lf 1827037) (lf 1827037)) (node (lf 3326235) (lf 137447141425172) (lf 3326235) (lf 3326235))) (node (node (lf 128104447385737) (lf 7896044219945569435678) (lf 128104447385737) (lf 128104447385737)) (node (lf 129207314784459) (lf 141303082745889) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846282987) (lf 74768267247624) (lf 16846282987) (lf 16846282987)) (node (lf 3391829) (lf 1062977062656868374) (lf 3391829) (lf 3391829))) (node (node (lf 7010555477762724118670) (lf 7822203208151649861676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465169) (lf 891801246435426318) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946257) (lf 639588118403596300) (lf 62129856946257) (lf 62129856946257)) (node (lf 6862891436130552741904) (lf 909817290185850916) (lf 6862891436130552741904) (lf 6862891436130552741904))))) (node (node (node (node (lf 40134926082057) (lf 7600842263873569800208) (lf 891803993603883046) (lf 40134926082057)) (node (lf 11879686313) (lf 8855355984270085161004) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 17247649812) (lf 6107619411) (lf 6107619411)) (node (lf 16980582581) (lf 8707610877302113878028) (lf 16980582581) (lf 16980582581))) (node (node (lf 46731190542357) (lf 8855392002071987912728) (lf 1062960569982271562) (lf 46731190542357)) (node (lf 8389107757) (lf 9371900852629469298742) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 1157518573862993958) (lf 8389369947) (lf 8389369947)) (node (lf 1153061709118423230) (lf 1062927585304739854) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1319057) (lf 8855337961075482624028) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 1157552661139882058) (lf 1908965) (lf 1908965)) (node (lf 3309867) (lf 1044925280483049494) (lf 3309867) (lf 3309867))) (node (node (lf 59926403964965) (lf 9371927861033094037534) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 1044923633363648520) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 891787497707880456) (lf 130307900154029) (lf 130307900154029)) (node (lf 3309935) (lf 1071950177184858138) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1207006484530069517) (lf 9150666003643397701648) (lf 882798990956462122) (lf 1207006484530069517)) (node (lf 1515701) (lf 9150666019036560490540) (lf 1515701) (lf 1515701)) (node (lf 65426781003847) (lf 10805198870) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 1062926485793112076) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 101165808427144) (lf 7600770212876601507868) (lf 101165808427144) (lf 101165808427144)) (node (lf 4228309023) (lf 9298059835337991585850) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 1157555957258895398) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 5503139860) (lf 3350935) (lf 3350935))) (node (node (lf 3154452519) (lf 9372080982320913285148) (lf 3154452519) (lf 3154452519)) (node (lf 57729796874309) (lf 9372062995410194464846) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1071984265468428392) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 93466407550998) (lf 3522881) (lf 3522881))) (node (node (lf 103915460010125) (lf 9371783751342576058408) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 747686058225090572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574799) (lf 7305793433487435923464) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506553) (lf 130849266352154) (lf 3506553) (lf 3506553)))) (node (node (node (lf 43432789811215) (lf 9371648634557661675544) (lf 1062942978467528746) (lf 43432789811215)) (node (lf 8120639513) (lf 8855355985369596788782) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 141300532297754) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 765690004797341710) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069837) (lf 6641602571436743295004) (lf 51129237069837) (lf 51129237069837)) (node (lf 516145) (lf 9298140900131284402234) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 1157555957527330858) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 107757643005972) (lf 3178773) (lf 3178773))) (node (node (lf 57727112224777) (lf 6862999530218191224862) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 9372081014206750490710) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 141304022384758) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293515) (lf 1126008766681628694) (lf 3293515) (lf 3293515))) (node (node (lf 97318524510375) (lf 9150548923247225389096) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 1125988426924900364) (lf 131405532717255) (lf 131405532717255)) (node (lf 131407411798191) (lf 1062924286098554888) (lf 131407411798191) (lf 131407411798191)) (node (lf 3539327) (lf 765702104525652004) (lf 3539327) (lf 3539327)))) (node (node (node (lf 26939175837705) (lf 7600842268271616311320) (lf 1126007667170394180) (lf 26939175837705)) (node (lf 11585104751533025091610) (lf 9298276001523035996206) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 51133398212635) (lf 1157532867380150308) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227553852) (lf 8781415869095107444750) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 52231030431771) (lf 6863008536317934354460) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 9150666034429723279432) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 141300532396102) (lf 1826977) (lf 1826977)) (node (lf 3359007) (lf 90162369609750) (lf 3359007) (lf 3359007))) (node (node (lf 8560118009301034107016) (lf 9297996769550045495326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128656686547147) (lf 88519813021704) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846250155) (lf 891787497707831304) (lf 16846250155) (lf 16846250155)) (node (lf 3375457) (lf 1126030756914511894) (lf 3375457) (lf 3375457))) (node (node (lf 8781505959783715618958) (lf 7822230229749414133804) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965257) (lf 88520216166414) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991998988336) (lf 76971317035020) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 6346391609265000529936) (lf 1071946878650302500) (lf 6346391609265000529936) (lf 6346391609265000529936)))))))
set_option maxRecDepth 524288 in
private def p30658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac431586af0b0a142c28284330766464c54b4aaf8a2e1acc35885750ae245f431585730d5e2ad435a8ab30a1e141427e830505f6071c8c785bb22be2a542488541155e352468f84851a5d4666065865f18e5465e54e84cf12d9464e35786b515660fec3588ab700621acc282830705f618ac8c9919581da240a8c9c4a70d4a142c28282a10d0a1f3c3628765073246461858432a31f1acc35886b50a1e141418282fb038e16cc2dd85190ae6158c1dc918d862a18aa2f8ccdb17ae067464845ef8be214642f7518b8a0a0c1c17d80f0a313336c6a681d71975461e68b83c51ab545f629690f0a2f345e48be91850d6a1ac42b785b0a30b34c48c1c6171a9d460635886af0aee19ca8bfc537066926962a189a4a2fb45e46a686b50d6216c42b88d5b22f7186469a51798d6a1abc28a85170bd214946a651778a4a45d635a86b10aea16c28b9c6af09c2144a8acc21f025a45628b8c21f025a05e2475d171052e0a4c475517191c20a7c489516fa29e1ce28b0c40d22c145b617984fd021916a62d4851aa2d713d434b87d50efd45a60a18252a2cf0a9c8b2c11b01d9458e2978136a2c30c541b24983880e13548ad89830a260dd4237831c8c271ad4209861297932f1c5e48308a2bf0c5425a83b88aaf155c2ac851aa2bb1ad4309515b895a12bc18e47378e6e0ba28a9c5f50b95260e20391530a2525564c1806100be25524c1c98300ba295a8acc17902fe14d40a851578d2e45068a082e8a2ab04b40bf4109823204228a9c34d07d94546364878aa29f1b0c3dc47238f961c8a8a6c5790a35452e08d84bd2293012407751478f961dda3c3c6c70f0e13d28a2c29f2287129c2c681a907321c9c3b3c7890ecd450639a87d58fae1f5289fc37509251cb63e5872c98ff11d432846f18f661bc263ecc7f18fa0c2289ec521063544ee0f48198a2730a241288232a26f14ec28d51358ae216e2899c52f027144c610f82ab025a071a64ccc9919360c22061c11d0186142c184472f8f761cba897c57f0a3544b628e851aa25714a429783b6817f047405f512988de103418a8368a24f15c428d4c19982e30641845125881a0eda430c119023a2182891cc9d193e0c22890c57722292fc629d81508d731ae45f8511f848a08ca88ec3170a3543b61b790ed0311446e2bb91198a72146a061c11d0185445e29d8334820f046416581068ee31b7c3b851158a6e146a889c52f0a3544462c08382a21f15f41c1510d887a10e427a510b8afe442a398c7d70e61442e1468198a21315dc28d51078f961be287ec6ad0c02437617487a90f561cea869c1c30271433635486ad0b214306296851a8ed71f5c3b547c38e2e1e3e3e1878e984b43b41b84bf18e32061a5a0c6b50d621abc5a085c116752f760eb81db17e127ee28284fd09291ade09d86b50d621abc28284fd060a0bcc35b85770ce219cc14689fb0bd217ac0fb83e5092527ee35b8515136315dc35886af21b619ca38dc6b50d661c6a390c441189d1afe35f872093530dcc3add0ed03151c7619b8339063233ca38dc5450a8e2d5236fc7b30eb51ade35886af21ba19c486e86b10d5e1adc3398273051a1b7c66f85251a9a147c2968d41192a434c0ab819f0d771c6c09386bb0e0d1c3635f870c8dbf1b7c2928cd302764304179830503f21ad41808d310a3e14b4697817b191617d40ab89b08dbf141427e84930a3e1494296861705f60c140e4813b05e607e46a786b50d5e1b7c6478cd7033e075c4fe89fb13f216fc4f9837513e91b7e1808305027605ec2fa86df02ae325a36fc6b50d621abc4d889e913d626a42e2858d13aa0dd44e546b78d6e437428d46bd8a56146a35bc50509fa124c86e86b10d5e14543398273051a1af469a8cd321861c5c35b86df0e392f461d2831c8e3b319435986b10a16141418382fb0c5618b48788423046a03b460f843317ba029c06b8bd08d7b437435886af0ce60a3413985150a0a13f4249847b0d6a1acc2858307060a0bec315862d21e208d40768433061643f45ee81c70b661af45dd8c59219a31a462a81a1220e061235ec50505f60c1c07686bd0e392f7635a86b1060a0bec1d285b10392014238ec28d0e07185c67046bd84e6430c38b871d0d6e1af438186f301a2185c64b8c2501ae04ac5ee819b074a014287eccdf192a43f4869819f220f04ac882d0f50e2d1dbe3a1876ea2031ad43589100a207035c06847758efa1dd23b9c79d0ee544060da85b2a1ff075c0c350fd8d6a1ac46a68cf1074616c287dcd57078a343a87cc0d7014d43de28a86b50d66143c285853306ca15b287ac7c30e051b2e3e186caa1e7022c03a4a818c862a0259fc63f167d43c635986b1048a18b253ed0eb06e527ee35a86b114fa27ea877d0e3061d43b638f90eb8efa1d7a874c38906e11c3e35c870f0281439e0458366a1bb1ac4357857d21ba437c33a50e586e20c4c871c7570e871f0c3a150e1862a0eda53ec6b50d62162c2c68a7ca1bf141427e849293f727ec2c389f8a1bb145c86dc6b30d624366117862ca1af06941c790d581ae0102869d0c30312067c64a50d187120c4a867c22b0c591d3e3e2874ea19b31ac0eb8c58a1971ecc38d50c998d634942438d34a18f1f1438750c58d6a1abc0f685eaa187075c0c550c19a6a075c65850bf860a0c040a1817aa17b143c285832906c5) (ReplayFast.packedGroup 6 0x12ac15086850fa21b1c37e80e3051e125c56280cb163116ee36287a88b6f16ec28b85b68d8745dc0e3463581aa066c2c4803300a62f5a2b6c6b50d66159401285628ad715b428a856a87eb13f418382f3021504c65ca8b9106722e82080c64b06921ef43d5875080d31ad43598131025a15b2021c6af0d6a2acc3598ab500d22a542a083ff0d622adc3528505060e0bec0218a03041e162414f86030f4a1b043e4868509564652021c1010a3e1acc35886b500d2158c31685350ada2abc357830506020bec8b8812d002a074402185fd1115010e01886af0d6a2acc3598ab500d22a542a0846107fe1a9412f864b0f721b0c1fa81150dae240c0218825042a02221fac0310d5e1ad455986b3156a01a454a854108c21ac455b86a5235a0fd42c38825008e2a5a2fec50b060e0c0406041018d5e1ad455986b1156e2abc3598ab500d22a542a08d3d0b0e2a5c2c48a0308c2142c18383010bfa00c40238049104a240c08083f48bfb1abc35a8ab30d662ad40348a950a823084282830705f62f4c078890301ae319a1e4c52b0635040612f80c1111501a635986b10a1e142c080801500d20f242fe836887931acc358852b0c5501a62878101002a142c03483670a7e1e9c18586af0d6a2acc1e48a9707f61ac455b8587094e1a9454f803107321d8c3b286c10d8a1e943e7860305c61a12034c7a706162abc35786b515661ac455b83c9152e161c5bb83fb094e040400a86b3156a1a94182830105e60d3c69e8543136e05fc0be853b02a22a7c01883990c6a1d8c36086d50f021e9427a8069104a013c10a80850366466a034c6af0a1e0c1c182809900da01a48cb4a9f8d5e0f2454b8101002a143c1838305013646cc41247a78a16141421943c98202005435a86b30a1e142c1e487a7062a0da487b851f0ac91e9e35786b515660f244db8101002a1ac455b850b060e0c0454f85891406469c41280190f4d2a7e35786b3156a1ad455983c9136e150c5578d3d153b147c3bb43c98202005455786af0a160c1c18083c91846031444580b718911dde35986b10c550f260808015155e1abc35a8ab30d622adc287850b0a0a16248ce8a03234e20941e483c106d200c4024853f12060fd431ac101002a1abc3598ab50a160c1c18084650f4d0fd635886af156e0a8425586b51566100c10a81170d662ad435283070c961edc3dc86c10d861be436b878301c6021427a80fd00aa45b44b643c98d5e1ad455986b1156e1624501919d020200543598ab50d4a142c282830706020bec1858315153e117425183c90a7e192c3db86c10eee10b4062888b013e45221e4c6b10d5e2adc18a86b3062e1ad45598101002a16245018305060246e40bf4101955e1abc3598ab50d6a2acc3588ab70a1e142c182830107ea14fc2a189b702022e941b4817f0b12161c2978a03152e04b418a863482031abc35a8ab30d662ad41fa8543136e14fc55786b1156e1a948da91b7004a008c4458825022a11942018101152e129c2c391b30062022436a86d70db21b6c36086c30d8a1b1c3b186e90f0a1eb41cc8397017613d42ff830b07922a7485e8aa7088a353a8d9c6af0d6a2acc3588ab70b0e2abc5eb80352379040635786b515661acc55a83f50a8626dc0118825004a222c8db91b5155e143c282810107820c5418b91b32376280c01991bda316240a8ddc6af0d6a2acc3598ab50a8626dc55786b1060a0bec0e891b9825a18d28d9c6b10d5e2adc3598aaf0d6a2acc18282fb17ae162431a8a03025a0742080c6af0d6a2acc20186b3156a119408a8505060e0bec01880890dae1b6436186c50dd21cec3c280bb232a1ac43578ab70d4a13f418382f309560a8427a82e90202042c4b643f58a1614148ce83f5236610ca8cec6af0d662ad428583070602097c8db87a7818a222a1fac6b30d620fd45d085fd8a3e18aa1fac6af0d662ad454f845d0d622adc352864b0f7a1b1438a87b90d861b5c35a8ab307ea161c54b858914062abc2878505060a0bec8da85fd0782074418b812102c618d409689b68bfb00c40238825022e46721fac6af0d662ad45578ba5236e34f41ac83610d6a2acc8da83f50f4e1b0c3898d070bfa11944458025136e004c0b051b784ba097c4db8025111517f65578ba51a7a0d641b086af0d6a2acc8da83f50f4e1b0c3dc86b3156a1a9432543f5955e1abc35a8ab30d4a143c28284fd0c0617f41fd83f5080616f454b8a9d104a0f0404583f0a36b084c10a89b7004620928d9caaf0d5e1ad455986b1156e0c5454b8587174a0d8469e519d88060222557c525155e1abc3598ab50d6a1ac428585050b62467422e8461153e2a5418a8432a363122c68d51af842a100c301519d8d6a1ac455785b10b661abc282830705f646748a4d149120546768ce85850d5e1acc55a86b515661ac455b86a50a160c1c18084ab05421a148d687c905ca097412f86c1136e222c3d280c50c0600941ff8a94a35b0a84255864b0d0a46ae3db91a98f961f228d3c50f060e0c14023809aa34b08d431651a3861a46863a6870d0255467e385874b8efa1d2a8cecaaf0d5e1acc55a86b515661ac4287850b0a7e150c2a089b7152a14942d985b10c56463c18a8362a33717fc02a85bd03f9464e3dd87cc8ddf1b24377518f8d661ac418283010a3618b429d812d02f52abe55785170d66)) (q (ReplayFast.packedGroup 6 0x29144fd850505f60c1c07786af0a1e1be42ba8581077a030c41986c718d2240c6a98d21091624e2419ca0d0df215d417d830515291be65068a4513f61acc358830505e6065c0cc8bbb0c56146c29d85330a6e07fc8c7919922fa141417d830701de143c1828a8322be17f4016809b0df220cc4e48a3c97770c1417d852d0a4a0742522c6b10d5e15fc3394a3d97a6319c06b8c20941b283428286b10d5e13f44fd86730afa124a506c50505f60c1c07786af09fa0bcc8cd917d141a28f457089150192042c4c04a3d85f645f4282830701de1abc51e893907ea308a51ec2fb060a071c35886af06020bcc065893f11da197c6718be1033a3262506c2fb060a071c35886af177631646398c55033a291451e865f1419466e35886af0ce9466635986b10a1e14141f0837d0706145c28c8573066218ac8cbc315078145de0668c72a2b31ac4357850509fa125c2b8867292771ad435880c30b6e1b1c49d51438d6a1ac429285750b65437686e8602985b24f42a188dc937f096435986af15ce150c4df4c238196031c4cf4a83860a0bec36181d091f31abc54188f89773331462b8c9f16d709ec0c44a838d621abc5418a7b233229525b4c0cb18e52d6613d8a5492771abc18282fb17ae073442287fd0072206a422c035006e23b2419c2590d661abc5838845153e27ba37cc2590d661abc49e88dd0ffa20cc42f42598d6a1abc282830705f61be412c80f112752a568be81d0934731841c78bba915745f40e385b284b31abc35a850b060e0c0412c80c11155096635786b505e613f412c83070216268c28580ad089a2d62521c2a109561a048d5864884b31ac435786b516d60a8425586a504b21b043e48c230df22ee454a86af0d6a1be417d830522fa074452181a518592a5635786b504b21b043e486b116d60a8425586a50d092a2e01c8bd693d714bc18d48418d8e030a12cc6b10d5e1ad45b582a102261be43598b690d4a143c2858307060a1b9c3db8259151617f4455846504be02ec05c8015013e026c5a488410032006c4f58b03152a04840968a430066450c8ac8368a2870834185831501860ff48a14a958d4a0c14180915902fd096635786b30d6a2da437382590bfa22aa12cc2590226119404e80b88df31ac435786b516d61acc5b480310bfa22ac08a846504be2a54545917723161be28bbc6b50d5e17f48bb51758a1613f42264a958d5e1ad42fe88ab045a45d454a80428e2b1eac38a4a958d5e1acc35a8b690a1613f4627844d1529465617480bb0e721ba63dd86e88df324ec255809d11361be405c51938e720ba28c5c505060e0bec0765177915645d435986b10a161414317862d0a5610ca8bac6b50d5e13f418382f3045a010c08580ab134545be2908562a2b314fc32551498c9645bc17450f7822a02f404490c58dd21eec36b4d318a560eda624c1d9197d308e2c28684980b1e243764b95994e332c0eb8d0a953f151454f4b918d6a1abc29c81f50bd52ad66818d1f078a350244dc2a101c904c644d813119ce0cf467649c98d6a1abc4e485411569272635a86af13922c0a5bbc30506024552419c54310652c8e35a86b1163f14942d94b1989ea2c4e37487bb0f051b1636286d88dff1f5c37f4779a3261de2576c16910492b1618282fb009a074244dc1310686226a4c4cd071a6210fc6a746c78d6a1ac435786c713122daa55ac54713d52ace6a78aaf99e60e2469449c98a86272254fc01d17412a5631f8b58944b1acc35886af16da18fc5af49d189ea192c8a787829313162c52249298a5a18b2361c6b50d620c1417d86c30b6d1b1e35a86af0d8d226e19d8d028d8f161c2c68a428c6b1ad4359850f0a160c14180817906ca14d42b140c38c6a147c35786b50d621acc591850b09fa0c1c17980c30aca14cc316822d0bfa010c44d810b0896262458980ab0c7e313a061d17d0d8e1abc35a8b1f0d622c940618589144a18d428f82fb060a072449486b30a1e142c2828307060218b431580ed045a10cc026831906c202640bc81eb22b1030e363917d192218d435986b10186147c316862b046a108c4e88153152a33bc54bc36106312a561898a03a33e04a24e8c6350186147c35986b10c561ad428585050ad60d8421949b78d6a1acc29a81730ac9030e3638ba50d5e0c1418082fb05e63124061889b016e308a494c6af231624a436386b5163e1ac459282fb060a45f40e88a250b12240e5eb8c2301ae31a2364c6c90db920ce00c8ba08c6b1acc3578b230d6a2c7c41989d10a8645f4363863505f60c140e8850509fa0c1c17985fd184203b46338c470216226c02680b71312240c5d04833a2fa1b1c31a82fb060a074435786b316461ad458f84fd060e0c04179817f10662bb42a08c670bfa311c08580291312240e04580f5180920ce36382fb060a45f40e88505060e008c076804c8c6b45f436386af0d662c8c3588b250d6a2c7c1828301144a162469e85410a862bb44e8817f004620cc31a8929009e462a412c52d026d1f2e2bd90c48f53143c18383050046026a3d3c5230d6a1acc29a816b0ac91b1e35a86b1060a0bec2db86c70a4a45d48be81c68ec70c3c3a8d19f024d1b1e01886b10d6a16dc0dc85850d5e141418382fb0a4a16c42b885730d8e03b449446f98df21f2c37346c78d5e1ac459286a50a0a13f417d82f30226) (ReplayFast.packedGroup 6 0x30b630b8d1a984b068450f4c2386d6268c2458ba098430dac4d1827b1741307e12c8637147d306e527865714a5306619c830e97b705a409a4bc197b60e3c6a64bbb940e199450e49a3934631a25d0cbe1071e354a5bbc5f5078a2ce247ccc25031123de1b5850509fa125c1b8836f16da23dc2e1c5c50b86096247bc6b511f216fc52888f70cca2da25b6cc6b0916356a5afcc6b04f6356a5a5c51521e12c96639848518c92c561468672962734ac30a8d2896171a446944b0980be01844ad4af38c32334a55bcb17162a162450e4a95952a338a50cc0c30d6a1ac458585bf143216245864a9d8a32145435a86b1076616c2546c5190a1e13f4546853707d9295e52b8af30b822bba54bc53b03f12a563488ce0905325544144a8d8d6a1abc18282f30bde17a429c81f69507044c04f825b01792a06311851a84271ab410985450c05292e2e5836f148b43ac3cf4a2589ae1a8a4f8ca4b150229ca49fc40d095e144a300c6ad0c0124f620a809681e3046c078493b84420732492c2a10d05240e27282d90d4523762908a96915b0994376489b8a4e0c62423c5270639211627b84fb07791ff617e82ed0f7314ec29b81fe81cb044c14e803301c91d5612f846509ea2c4c05c46ed88da030236ecd4103ae32da36dc50f0a0a0c1417d81cd077a24ea36cc1eb0331191e35a86b30a660d3c8b744458ea20c421fdc5292201058e12e8162841f11942018215022e150400d808906921b743a08754818b1e2436d4025842a100c04240218042226c35886af0a1613f418082f3004a26dc06283590bfa22b422882530ff9040687881c6818b0c0435886af060e142c1fd8021004a1acc3588a9d0d5e2c2400a8b6d04b21a94285850504be4644080402580420314012834f0d62142c44d86b301db1414219862a818b1ac435786b3060e0c0428580c5115a226c27e844b0c5a083c1168ab6804b1acc180802111361ad4182856b0ac614d4878817880430c1c28282fb01da1abc35886b316da0964287850b004211141b48b090a820092222c0210d5e1ac449f86b316da0964287850b0a0a0054222825f08ca191c2a08543161227c41b1802300d2211c0188215080643dc04f84331695191e0108024888b1ac435783070a160c041fd40258d621abc2858505086621145a540218d5e1ac43598b6d04b21a94183850b06020c2c0108b09004a0054080825f07f70304456402584b21ac435786b316da150461083070a160c040628ba107f622b2010c6af0d622374546893f0d662db412c83070a1e142c1808021018a0d9c4568069004a01445bb89f10a8630845d083fb816e311a012c89b0d661ac48c640218d621abc3598b6d0042097412f89f1004a22b2010c351002a1ac435786b316da0964352850b09fa0084456846507f6150c4f88023108e085420186470c9211245af8445164a0c545a5809f183e249460d4445822612a401a80890dba1b643a087ab0f161bac27a84450175191e12c8403042a1ac435786b316da119408987b90f7e1eec3c486d70dda022405e8035013e2c9418a8b4a87f71ac435786b316da0084456846506a2005408982590d4a142c27e8c211a5e192c04f87b90f7e2d2c3dd8789062a1e0c3768b2501760fec254910d120500861a880150226226c35886af0d662db412c86a50042009442389f1042a100c2a18d2f1a06249432387b90c561eec18a86d7164a00d404449258d621abc28584fd087e240e2248b5e82030ffc2a084610201237644d86b30d62469244dc51f0a561ac435786b316da0964287850b0a0a10cc5a588450a82150c58489f106c60da40128023002a22b4423821504b2100c35886af0d662db412f845d060e141417d8069006243dc04f80ed127d21166108ced084a34ba3fec20f156d1f260cf8c8e8df312ac44d86f90d091ea61a88318841f1ac43578a25041e2d7a37ec4230c55038625582a10d0a038437cc7d10d8f1e2437e46c186a200b2107c0b1189d068e2c0851a80d31acc35882fb05e61be4034828f22fa308c28282fb060e03bc12c86b50d661ac435786a5148a2a542db80c307f61b1c4818bd7192224f449f88ed108a068c253820f0ffa1b04342406984b2143c28286b70f5201a436187c90afa15c41de47c98a1e1414591851b0a560f02361c6b50d62145428c853b0a6614dc2d987c880d31be43d486b704b201a42b888dd0a7614cc3618cb691bb2eec28d46c38a7e096437c86b70f5201a42b886b317761b0c28282fb060e03bc357830506020bcc29d918f1782306406b8c2c80d31acc3588bbb0c5618b42878505060a0bec1e081cd03a20c5452280690a7614dc3e4ccbf196e17d465d47a98ca61ea48be8a828f53096406183fb0a0a0bec18380ef0d6a1acc35886af0d4a16dc363890317ae24f449f88ed108a129c33e820f0ffa1b063e486c10f4a180c2a1854111ba1ea449246c38a1e141436186b718ae14ec8cc851b0a5614945dd83c1228546662878505060a0bec2bf857d0ae20ef40e69143908231a2361d17d2286030c54186c30d8e31a28a1c2f305f61be414786b30d622a54611c51521b12a562878505148a450c1de83c10b021af2522cbbb031e146a48aca3d1272245406688cc947b308c4c080c915c1283663585f518cd20ce12c86b10d5e24fc49c89150cbe161c6a946f9941a))) (q (q (ReplayFast.packedGroup 6 0x2be236ec6b30d5e09644e489ef0a8a2c1a31fc61919fd114635a86b3135d040635986af04b22d742a189e281db29a407682fb05e60a3c31f86dd0a762a5c8b7810104f62a7434889bf028e1142080c5190a2a1ad4358830505f631bc34882590bea31a42d885b3075204024d7ca73135e150c53846dd860a0bcc53481f90c7e14fc17d828f01da1abc29e86dd182a30345488be48dbb146428284fd07c212541c1463f8dba14d435c44518d5e1acc573850b09fa010c31f845115b11b7618282f314d207e417d828f01da1abc56686dd0a6629dc4ef8a55197e315c5678cc094ab1abc28284fd15962c2c52a8691092a450a585c27b0026317a565c6b10d5e31bc13d8a5514a6195c4fd8a4e93bf0bec179828f0d5e277c5858cbf18ae1a4413d8acb06ea2b842448cb09617277c0eb86171a691b763578d4118ce1b746a28acf8d222d62566ccc51a9214cc0c14a778a3229da565c2590042146428a86b50d6216c4061858723112a4613d8bed18222f743488a5494d303b45488a6895872a5c55fc615153b186469b4a979abe185c69d46b98d723522548c51907ca29de4fd838294d3305430a8c1094a326cc2a18aa2947b1ac43578a6d14d6283632c86571351275e4ea89d70a8227024f7c6b30d5e27244f749f18d661abc4f849f9965e170459449f193e227e431e863b149127e635786b313e2010c31f8a748ebf1d7c3be871f0cba062a3cdc7c50f35277e6ab81d7198125762a089de91ef2d4432c8b5291572d9c4f4854716011b6e3588043151e195c54846c38cca197c010465d8cc6197401046b98c2a3512076c0ed01de141427e849705f60bcc14786b10d861ae46958c6104f61b6c68f88ab183627e2455cd25060a0bcc0fc8145161626fa36dcd25060a0bcc29a81f9115634a235cc6c305f60bcc14785190a2a1ad435883050db61ae42d885b3070a452c0cd81870e3e1df43af836f06e223dc5b6848b03f20f1429d8c5e8d731b6c361850509fa125c17d82f3051e1ad418286b90a6614ec0fc89f922861a446a78d4518de17d413d8ac28d731b6c361850509fa125c17d82f3051e143c1f586b912ba28f2505cd4d078a341a4aec61521f51ae617d82f3051e0c145af827b18d2317c1e286b9141a14d40fc8c6f11571a444fc46db8d860bec179828f0a32145435a86b1060a1b6c6a985b10b660e148a5819b030e1c7c3be875f06de23dc54b91868db71b0c6ad82fb05e60a3c35a83050db6062c38f877d0ebe22ac299853b1a9207e42fa8a5091571ad4358850f09fa0fac8c38acd1596161c1b746db8d86356c639850509fa125c35a8307060a0bcc36d85330a7635240fc85f514ee0334085895c8db7356c35986af0a1e142c27e830505e60fac8c386b90bea352429a81f91abe29a4536863b08a2298a35cc6b50d62172c5258b3b0f36163435c46c38a7214dc3618cab002633ea361c50509fa125c36185bd05f60bcc14786b50d621b6c0c5871f0efa1d7c455848b149e0dc456d8adf0bca0e142c391788db709ec45546c38a6e14e450541838026345a076c0ed01df2bcc67140ed8a0a0bec179828f0a32145435a86b30d62142c18280ed030603bc2d9862b21e2071c54e84328307141427e84971a563184692827b03ae170c655910d147903be076850509fa125c17d82f3051e1ad428786db01de060c55f81d70b8628f41f5910d0d86315c561c48b15b52afe35a86b11a9a2db45048adb0b122b7a55cc515063128f635886af15922b3c32b8acc83071ad45af818304f6075c6348c570a6a14ec8868a0d18be0f1451546db85f60c148be81c881df03b40e98c151ab6075c662910d07ea01e2076c0ef0db62a7428a86b30d62142c07646dba202141417d82f3051e14dc357853909fa125c3588a0b0db622ac507c48b15c2269e32a8ade9157185463746db8a6214e429b81d30d6a1abc2f783c30a0a0bec179828f151a03bc36d88ab070a0dbc505875f0efa1c7c27e8497060a0c040c18b4b04f62ee40bd8c5518ce2c940ab89a69417345c502c0131989268e21f8d3a9157141427e84970d62143c28589a306c6282c5078a8b1156347c67d8d2119d60ce4502858d157d22ae51e88aa95171ac40618ac30cae2b0251ec6b50d6628f42458adb15ba2aec2c585411a7928f64198c68941f142c28783631a56352468b8d5319ee0e2419c8ab89417141427e84970306282c13d8c6118d231741c48bbb0185282e285850f06c634ac6a48d171aa633dc1c48339141d268e28a850f0a160c64873804e9157062438f877d0ebe0dcc2458b2490670e2462e46db85f60c145a581c881df0c1417d85150a321ad43588a8d03a61abc2f788ab0a0a0bec18380ef09fa125c179828f0d6a1ac42878305039a0ef436d88330306268c51e865714162b8c561858b1a4128f635a890d15b62b042c58a8a94171ac461186571585268e5f081a11aa520ce2878505077a13f424b86b1106628245058a071846195c69548338a1e14141de82fb060e03bc27e84971066268c610827b1a5520ce5dd8a1d16d2238a36dc50f0a0a0ef417d830701de13f424b82f3051e1abc36d80c3106601ac51e89a2a2df34d453dc6171aad27e6357802114f6197c52a48238b7e208c02f895c93eb27e42df89f4a2871ac46ad8b5f1835443628784fd0a7214ec1f551019a52) (ReplayFast.packedGroup 6 0x542410c1eb02a11b6e28584fd08920c1c28783eb0e42114628284fd0ca612443578acf078a34a4554869116a5040628584fd08920cb41828301196e330452a869108a20402196c32d0db6145c4da8a96865b004c19643fb8a560d8a196cd03060e342c32986db0a2e04ec287850b060a0c04687832d0d220fec293817b06c61b72404cad7166d1c6e183917a865b342c6878d031a2e0cb434882588db7141427e86430b0215fc24885750a1611241838a971552436c47b8b0b12ba2a942fa89888c8703b428d44478a3e146a183c6af01da1ad42bd85eb03e226d4183916d0f96277c28584fd0892141424a87210c8634dc6af8c4f18de03d422346438e420c0417982530a1613f4225864300262722321cc5f18721b6c07a896488a345f40bd40438d661abc2288b3f0085114631d864315350cb668585f51a0d051e35a89d7028e151c2a18aee828f1ad43598b390a8a2bc2076c0ed00aa0c1417981470a6e14ec0ff832d086a2bf4534845113e2002c6604451828e14ec18082f304a50cb60768055028e142c27e832d0e361134076853b0a6e29a402a82f3060a07fc299882101da015429d82f3060a14dc0ff86af14d229d43598a730d6a29c4299832b14b2150465b8d411a8a1a4435b8d48865b03b402a81470a760bcc182853703fe14cc28c83070a1e142c27e8301032a0cb4228817b0366025c38d844d0786202238dc30722d9114628584fd089a0cb40768055028e14ec17983050a6e07fc35a86af08a2170c53885bf14e9114619680ed00aa051c29d82f3060a14dc0ff85331a82114403381470a6e34d40768055060e141427e8af91ab612548b68c6b088f12244c9432d8a3203b402a81470a760bcc182853703fe06542998515231e03b402a81470a760bcc182853703fe14cc28584fd065a113435a86b313a62ca459589f90a863502196c0ed00aa14ec17983050a6e07fc29986af06560cb438d8cb71a8235140ed8a750d222be46a441478e420c14223853905e603b402a898b03fa142c27e84490a1e0fc428c814714a20e0c58386af0a321ac433989fa828f14e429a86b50d661abc5948b2f165627e46ab8d410c7a150c54c814713a5280653b8b2e92bb25746ab48099042018403388089317142c27e84470892143c07680550a720fc457c8a2713f60fd48888a510e422b1c4c58a0122ee2c9a513caf90a1613f422384490a1e03b402a853907e214d428c85150d6a1ac428284952222294458a8a65031a16cc5148a27154a268c4c48aa915b1289e5008a271aa5299628584fd08921ac43578aab14da29ac532865713452c5627e8505092a142c22486b50d661abc0e98aab13462aa45998b31166e18ec2e08d56955727e45008d5a93af1ad435989d69347345c4d18d5e94ab29546604a278d6a1ac45948b2d0b12289a552cd031a8a10fc6974a8d8c32356a531c2fb05e61adc147482180aa1ad435986af060e143c1828a6314e229d453989590b7e017c6a0882108a2150404c802314b129465288b351a15111e2238cc11a6e1adc30c8d5e9403141427e8495159d111e28584fd089203b402a830505e6111c0fb8a0114d22a340058a54951b1acc3578a750c6e29ca534ca6903aa076c66f4a699892327a52acca7087e32c238dc6b30e362c92500c4470a1613f4224830105e6094c52a851521e20c1407680550a322a3429885150d6a1acc358830102f629a42d98aab14022a845528aa3136616242a18d3c955703b400686da94d3146428a86b50d620c1417d81c9038e0ea42d844478a2a43c42234a51879a0f3c67d49b58d621abc58a46db994e093461c444789fa03b402a85190a2a1acc3588505060a0bcc55581ff0bca111c0cb828d092a444486784fd060a0c04298817b0a16112452a86db196e004c68146db8d6604045348a5109fa141424a86b3169618f45548b4e888f0c1418080ed00aa0bcc55581ff0a6205ec2f2850b09fa11240c6918104a627ec88884470db6352469d8c731a56121c4da444796962aa447b84470c86279c6814b4b998a093462949af89fa143c02a83f11ab6342c692895d078e2b3a4aecd0b087e34d238dc6b3135e1c6c4ae4b35878e3492555c51915552c964d78afb0a86270a555cb0703312aa655491b118c92aa6244848518c126d635a86b315562aa42a189b493cf1acc357825916ca150c4f34aad8a0a13f424b46db8db61b0c35880430db619645564b0b8d6a1ac412c8b610cb22b6a583c51521b503b60768afd95862be635785190d622c52573cd3d071233b256cc5f516612b5e3308655166928a635a86b12192353459a8b310b1228a256ac6b50d5e295a567c6b10d5e2cb45978657164d23de35886af11ee1b0c56c865715ad2b362438b269597161c06148419a5234843488840956f141427e84970d6a1ac46a68d2516da2f0455b463f8c7e345a4f7c48b06e523de35886af11ee2b52390c72113de343a390c4470e4127e635a86af13f2298a54ecce10c2e334a076c6af0a321ac407686730a2a1acc86c4a918d661abc12c8b5d0a822bf253bca990c7a2caa534c6b50d662d5431e8aa094ab111c4f7ccff088630e2223c43f088e310a4d7c6b5135d278e68f8ab51351277e60886171801272630b8cb081df437c33840ed81da03ba455c6b50d661ac445547218e4234da4d7c9dd0e36)) (q (ReplayFast.packedGroup 6 0xa3a8a5c5710d79450e3488d448cc31ad435885710b6216cc1c2819b0cc2061a8a0c571218144f668f8cfb067233aa330c6b10d5e1c7c875837108f619c232dc65b0cc200824fed0f113ea27f2886c30506020bec1798c8f18fa0ce464150f18b861ad43578a2b0b8228ba56ac57307520dfa52ec6b50d5e2b542e18a5b0b7e2972877c52521cf15cc32150e38a52146a86dc0ed0d6a1abc2b785eaa19f0c14180817f0116462c02650c98ae60dfa6a0c7d10d09346e2f386a29997099c32843558a2e14641aa833308d6158a660c21d0c1d32fe16a810c97eb2fcc5fa8512996300140078d8a995701e40398c9f8436026a63fc005001e3632623c3c506dd31166238c45061131ce369876096cb1a048d48736966f148c0bb835916ca04d41988223166d290e521804098d714c428d4c5f8a962a660cd8a9898bb087c0e64c57821601e262ac2ab042e0c22629c537066131266328c6306112da62978b69044e0c64207915c8e1f1c3c38c4c398a0e144408d811f076e0132611c47301813086111860e977314d45dc4c1ba29e192a5fec33b1b452f9625a83bc97bb10241984bc189be11325dcc16b02992e568a0869894e70d0c5394b6d8dbe0dc25b4c52f0c26089c1118134807f068401f4b658a4605dc1ac856696c30cdc21a833296532ca43b04b5f830e2d7635f87a096b30d8489e4b538cee19cc16989d696a3050c5134b4f809a085c15781c88d1f19ec3478670969714841a783188f8b0cdc3e24b4184da05ea59fc52b06310236046804a96731b440204b378812183a59ac5770d792cce2fa854c82df05bc0a64b318da61d32597c33506660f0c19b8b2da1de0dba594c6bf030d2c9e1a8831a964b0d2c1984b158a660d3c1984b0782aa049a57ec1d9030d2bc62998af095f30e142c94af1869e0cca56cc38508460c7256bd105030d2b3e290851a959b438c1b74ac78d1e19ca555c1d5030d2a9611a81389537022c0154a9982a604d2541c3431b3d09265768169049205340a782cf061129de33d8594848f091c0b388248f6f1edc53ad1a90d0129ce1c4830e94e3067c52c4a6d846a18c23e2c7c5066129961c48425062529660af812694ab10d41e1833494871b4438f4a2983ea0532513c151029e074c0a986bb030d2896344867694031c2c38f89fb824e27e60c3815303a605324f8c235033604e24efc5770a6e4302492c2a50399240e3c387dc904714bc18e47c587860dba3ddc35100511ece1c7836e8f6317fc2dd87828f571a3c23d86788f3b171441147938d52290a3aac1150ea91be608986f88f1b1aa48d647898d5e240a070c11301c11df622f8a828ea71aa4492474180862e52325c6ab0c95038e08980e28d2f1a9c34b46998d4e1a6234ac6a70d29020e08b80828c931aac324467f8d5219fa044c1170111021608b80848c071ab430140bd822a02f205cc115017102ee08a80ba8d031aa434046858d521a1233ec6a90cf91a0e35486828bff1ab42ff47298e821ca2399c7890ea51c063c487008def1ccc37b46e38e661b8a369c7330da51bd63be86f48da31df4368476d8f561db23b2c7ab0ec91c963d587248c371eec30d46f38f3a1bca370c79d0dc11e2e3d987928d9b1ecc36647858f8a1e3230dc7b10c3513d63c584f48f071e1427a47818f0613d23bfc78109e91cf63bf84f485d31cf4174473b8e760ba21ffc6b501da1abc2f44087822e021a081c1110205084e1ff821293af1abc51249d38d6631fa49ec11f12791bb608e86ec804b045c01249c98d5a46ba2b6c0ed0ad926be2379160934709a48b84965881a457a456c5c31681026e08f809a8133047c04c4097823e025a075c11b01d503a608d80e88217046408546118d6a1842307c6b50c1d183635a860c8c171ad430540c1823a0302351c6af0d4519463598650821b046408646a18d5e1a8234fc6af0d3d1a36358868c9013047445647d7855e452a3e5c04319951cfe29c87ca8e73058417487390e271eec389473585d213d48a8873e8e5712f41db46db8e6a0ba231fc2e90e821cfa31ac53707d20cd2228c08b009d0806045807283f707ec1778200865b1e9c07686b50d6615944db8634860f1f5c3954043860e15fc02143078c7e0c1c021858108a10c1e287830709fa010c2c083eb101213f402185810a1e0c1c1f5832d1392004c36d4451860e114428284fd0922142c2248d57135e3032021c04301da111a404c3f5020111464e4850509fa1244287830707d6142c22486b10d5e114438d83c51552202238dcd29087e346a196c3070e36356a021c9b5008618fa080c1eb00f1010e1968101136a33141838d5b12ca143c27e89a307e230541e780429347160407681eb104208c40cc40438a1613f422486b50d66357c6a489a300862cac4fc8b290a86050c4e949c98a1e13f41f58d2b230e27c24b2c101136a275c19689c90a1e0c1c27e83eb13be25944f8c4fd0a0a124c28584491a5634ec4d18acd18e5277e28584fd0892143c18383eb03d6442c69589a3230e2aaa4ebc101060e26d46ad49c9998a26d62bf89b48087010c35986af1401262e2ba81b9032d259652883c517f91b6e28284fd0ca61244285844914aa32ac1e28ace82031c8438d81010db6142c27e84490ca625944fd88f692cb194c18380ed0a1e141427e849522220fc40f5895d8462) (ReplayFast.packedGroup 6 0x197487888ad0b1a34c450c465d8a5a0bec182844300860724098850f09fa0fac8bb86b50d6219745e28ce3145a28ac2c389be8cbb010c32d865d135224824c4c6b50d661ac458e89cf0a862c82381c4431a9a04c469286b50d661ac42878505060a0bec295852d19e20edc1c480c31aae185431b8d5b16422c6c4da858903922882098c51715222a74098804321b62a344da81318262110c18282fb131104c654e85170262286c86d80430e05286e54e8a91151a2a4409889b519bd04c654e85170262436c5488a7a82632a748c08a9d0886460c098819f143614b464b4a1b8c2e2a72098ca9122de13f42858517089204c454e80ed0d6a1abc2f483e5143610fc0068c1094371abc28b80ed0d6a17a41f28a9d0d6228d451c8a370b0e286c1ba86711466195c5714a378886003460441318d6204c428584fd08921c8451b4131826214b428f87c988861f2469e41318302145c22180ed0d6a1abc28282fb02622ac42f591610a5a17c454983a522ca0142549c53f0886143c285836315260ce4886819f19dd2a4e01084430d661ac45828543138e050c5778a9295632a442218d4d033e14b464a41319522145c07686b50d5e04c42f5916e826314fc0c085170a1e142c8b081311562050c1fd88aa95631ac435986b516ce00842218ab115df18f4574cd4f033e325a098c53f0d6a1ac4287850b0a5e0d8c580813111552a76548851701da1ad43578d3521b617a467f83e5001a300254bc78b0b252a4655f8a90952b09642c3802095232a4428b86af0d6219c454b4a9188f645dc28b86b10d5e141427e84950ce626d413984430d6a1ac4352830505f62a4430b8c6f19c22de428f852d1a8a072464b85f5033e096452081890e3e1c5c37a90f501a6034409382c509a20a840ad815d22ad2a4622186b50d660c1417d8cd31a6e147c2968d2f0392322c2fa819f183d285628f8d48942717d45b149818cae26024c4c52d039124862218cdb19be2a5412c851f0bea335a417c3a506fd1dde0e4804a8e3b0c5418b87768bf317e48bb46dd80862a722fcc5f90086334c30b861921dd17e62fc819f22fa325c30b8c8a8bf34404021871b0a7e03b4287850b09fa17e41b3851b157e2a5c2bb83eb22de17d412c85fb030e1c643c2879b0a92454c31b90fa8bf7110c076830505f6074c87881c9039a457c8798bec8bf317e4359871b00861ac431686dd0e3a343a2fcc71b00861acc358862d0dba1c7488086b50a1e13f42fc882f160219542fd85bd078a0fac577482f8e36010c35986b10c5a1b74221830505f617d42a1882f142a2ca44e3482f8e3a19542fdc0ed0a3645e46af45f988861ad435986b1060a0bec57f8a13160a17e42fd81cd0caa161c0188ae90092011c490882f09560a8434087cf0d8a0034042471d8d66142c27e86410c6e112457d46dd88861abc18282fb0dba2ca450b471b9586340c38e83370d6a1acc287850b09fa11248c2857707d61c6c5aa8a91165616fc5bb8d248e37143c27e83eb13121c6a8c2c6b10d5e03ba5bbc4fd1a06142c2248ac30e3a0cdc07686b50d66143c28d857707d626245488b2b16aa16fc8b74989888626245bb8cff2303185c6874b778d6a1acc5bb916ea2f706cc09a51798aee355a534ca69181945de221918498f718dc34b4bc588860c1418082fb05e6354c64c819f19c52ef653a877e8be317c45e28c7b03422ef25e2c19f034a2f128b6c50f09fa1cfc0f583ee975b18dc6af471d8a82096455f844301da143c28284fd0c6e340c0218d5f1a523384687833d175a146c38e8577070a0ef46ab83eb21f6292c0e981d921e630423dac64905861ed43ea8696a1df03b46af912f19c1340e19b80ed22d931862268332988b34ac1c48cf6906720cc6304b638caa0962594c12d03912c8e35886af16451d6e3ad836e964719c4339847b04e626a2585c0ed06612b96045810b00e529e6681830506020bec17980111889279e3a390cb030919860dc83b88887110c35886af13ce29e457285710cc22c8c339818d0e05198622181d30a4a1982572ca79157e2b8e30b8d5e94f32afc53c8d3a93cf43bc88049e58ade146a4dfcb2906dd26f64de89bf0d86279a4dec6b50d661ac44f286c30cae2b8c5728543137927963588b0b16c6150c4f2865913752d8e35986b116c6196456e51718336049a54aca9519bd45b68ba833299f715d428d471b8e3633ea8b0c0ed0d6a1abc18282f303f207dc1f285e8826305a40985159a3420c3a873c3e115a9436e07686b50d5e0f7c2f44c65831a19ca221c52521ce03b4221857514a525760cc80ed12b930a62ba81b903292bce2b88a528887110c53cc57101da294e292851a8887110c54b4969824e1c2c53c87068887110c86d917a8887110c32986b50d620bec179828f22b225a4361865715c6170452949698d622c2c2e08969149d110e32982fb05e60a3c2214ae1a3521dfa221caf30a0a194c27e84910a16113447b86af15522b8413d8c6f18ca110c61449698b8225a253eca7d0e3d29e687590cb06e61b0c0c449698cb229e2443c887015a25a28a1d1431a912fe61298232947b067487a8126940b0f341e28bf88e83010c182830105f60bcc3a08a050026448a502cbed147a28125f6c1d903ae2fb23a0c7cb0e8228f468b49fd8d6a1abc4fe515f82d205328a8c2fb05e6)))) (q (q (q (ReplayFast.packedGroup 6 0xc142ac8043028e05ec098851701da06548b691750669051e09181290ab2110c180830502fe008c1a2850505f645945624129824604c4221850f0a0a04a40978147076e147c2304147824604a409782fb060a110c0e48521028d04a609480430262048c28b80ed0a5a151c0c283308a8f0c14180851f02f504a629681310252333c2218d211a4a143c2828c87033e170c6988443026204a46908d2502460c14180851f1a3e05fc2fa84510a8e16345e745c38a1e13f418282f307de07f44fe458d888604c469083950a5633aa094c51f02510d1e1b790eb0e1509765068d52825304c4091844301da1ad42878505060a0c04295852d076e05fc0bd846104ba04a466d8d4d192233bc1a385f117ae289c1c590bf018627cc2e08a1e868f110c69e8d4d0a1e13f418282f308a20d1c1f781fd14b904a6296852b0b1a32540948cf08b1b170c2fa858c8b8714b42958c8f025233b22c6c123060a0c04296817b0a1e04c428284430a560edc230825d02fe1ad427e82fb05e609642a38389071e31f46638bc9033e11441f781fd0bf627d2230c1230262110c28784fd060a0bec0e4846100860fbc585446188860bec18290cf03a104a6296850f02621414221852b076e0e2435986b108c218bc11a87030186048c0a985170d5e04a4385870721d61e2c2c685f50b7e0db423d865b0ce235222c6c5470336164a230c123060a0c04296817b02a6108c2c6825d08c2325466f819f0ea24342230c52b0a5a163421183890a1e04c42828443076e11842a3458d860a110c17d81470391151e0918305060205ec0bf813108861ad428784fd05e6097450f85f108a20fbc0fe8a190b86297a230c50f02621414221852b076e0e2406185bf159a434222ec6b30d622c842c48a20868f110c28784fd06720d0c6838ba5161611441f7425d8262145c0218b0b030b45b40ca414782460c14180817b0262145c0218b0b22da2572091d17708ba048c38185f50c520e2428f852b19d9048e3818123004211748bb85f5030a051c35986b104ba0d145868b2106522c4431d851f1a890d1609884430a1e141418b83b684bb048c010870308ba17040c281310d6a1acc358850f09fa15ac12e8b3d13da29fc58283ef00da00ac54f884284bb048c09884430d62143c282825d1a622baa12ec70322ee11742fa8123004217042fb8185028e0c7c0988461068a1ccc3df852b0262110c358850f0a0a0edc4e7825d0c950d1622186b10a1e141427e8345068e0c2c1db8b0d14c2273c1f7806d003a20c222ec50f02621ac435a8123030a2cec3598b67004245dc22185050a56147c1db8b1d155e18ec5ab845d217a0e244558cec824718a428781310a0a110c29583b7030a45dc381851f024617d42c48587018617044df8cd7136a450a091c51f02461abc35885170ce211ec12c86290a1e04c428284430a560edc0c291770a5a1ad4359830505f6151c2c68aaf0c6e28fc4da81c88a8f096435a86b31636272c1b687570e8618dc6a2854719e5048e12c851f0a1e04c428284430a560edc8bb852d0e061ad435991430caa33dc6228c9b1636272c09185478a8e0c3a314c1311a5211760988c2c830b14ac381813108861ad4358850f0a0a0edc0c280c308ba16fc58e41858a3e143c2828703030a0f341e1814722ee142c27e830506020bec1798389071e2fd45e48b0b15ca0da222ec70322ee143c098850508860edc32e82590a5a147c0c283cd0b860f0c0a380ed0d6a1acc4e58b1b14be0cc419b89e308ba18dc64b445d8a1e04c42828443076e1ad43598b1b04b2142c27e830505f6055c091830f17ea328c0f581c9198e067c50f412384ba1d1c3c585930caa18dc14f8123150e18a458784a308ba1a048d5864893c7143c098850508860edc35a86b31636096431b8d449243453c3c041858e060f0c0a391770a5a04c407686b50d622dd46438185004216fc26689e906620cdc4908ceb0d6a1ac428781310a0a110c1db8b1d07220e4c3598b6704ba278c211862906222a243a381230f1616424f1c6b10d661ad45b380210d4a2d1c22e87870f7e18dc3244921826214841a88d1f02be2e620c2c52b22ee1c0c09884430a1e14141db81850cbb16fc565418584b204c4287850508860edc8bb86b50d6619742c681851635197612c81310a5a110c18282fb0cba072432a89b51a55197612c86b50d6628fc0c2c1310c6e34a20a3d1770a5a110c09887030a2e1ad435886af0a1e142c18282fb0086072432e86710ce611ec13981470b86162c4f1819f030a1c7c8758921078a0dc41c4852b19cd278e0218ccf078a1f2a2c5cc87078a320a0a3c52d05f60c142218043039204c428784fd07d645dc38186b50d6214140a38a2d167617d42c58b0d076e148450841478a5a0bec182844300860724098850f09fa0fac8bb87030a0a278c2c68a19076e0c5c290814714231f2466b49e38d5e1ac428b865d0ce609cc338847b0a5a0bec182844300860724098850f09fa0fac8bb87030d6a14148788a2b0bea161c50c83b70a42278c66b465d8262197458949218a56147c1b18ab5227a17d4508465d8a5a0bec1828443008607248bb87030d6a1ac432e83c5230e1f2c641819f124200842df8a40924304c48bb87030a3e284c55a465d8a5a0bec182844300860724098850f09fa0fac8bb87030a0a) (ReplayFast.packedGroup 6 0x2b02094c8b1129a032c4a440c3811600a2010c4fd05e617f408584430a1e14148bb80c3077a00c40108abf0d5e04a40a381310306217a098c009028e04a4221850f0a0a45dc06183bd0062096401085890d5e04c44a788cd008e0a84255880d01c6009436286fa8263119412f850f0a0a110c8bb80c3077a00c412c80ad030a011c0c580250dae453c098864883171abc8ba883c830b143c282844322ee030c1de803104b200842c48abf0d5e23b40c1c2a10956038c36387d10d01051e2878505088645dc06183b706160ef401882590042162403486b30d621abc024804510f6206c107918d142d04a628282fb22ca14140108abf22021abc27e8131092604a42438939114e097c23287928263185c094c0430a1e1414221917701860edc3238259157e01a469d8d2f136217d469a40c3952a030a021c0690bf2010c0c240ef84f6062a021c0430262051c0c14043a20204c40a3812901de01a435a80ed0d66081428284fd092e15940bb804314c61ac4357832d04f6283a196c0051701081600987ca8253051c098813b0086440435a86af0a1e13f418282f307da07dc2f7820502521d0466f4185828e1ae2077c147026201a42fc910101de1ae4034844301da1ad435985650026054c68387cb1906345c0cf896881df010c0a39151028e01a42fc850509fa124435c804305f60c1422181c9026204ec880806901da1ad435986b10d4a143c28283010aca158c0c281790ada0d841db845101de17c440c8877143a030c5038a211446287c08b83f7042a119412f84c3093e0af412ec2970e69061603480ed0d6a1acc18283010aca158c01181788253010c09d830505e607dc22186b50d6204a40098a6714d6341c2c48184840b44045028a511819051e35b81318d661ad40768069040a15940219101060a0c0417d82f30262448c653814702ee001c5c5413180d2081428784fd02620fb41f589b7172215dc12e8d17000e2ec212ec0430a1e13f409883eb07da2e442bb9151155a45d439088f6840b04c403485f9196e081403485f90a1e13f41f583ed172215dc6a491010086335c0fa84431a7a0f0c19690ed070a0e2412e8cec865b09ec633425d81da0534034850f0a160c641b3802307ea01c2098c0690bf204c453c420580d217e40218cd722fa1f22098c04322020c1418082fb05e604c4891917d028f110c65d80690d6a03b43598563066e15940a98305060231dc0bc819f06c2051c651413180d21ad407686b30aca1abc3d382050bde0ffc2bb81d303ea050c36e804304ba2f1430a813084bb010c17d830508860724880832d08861ad435886af137e28ac5178a2d0b0e0972196d10101da289c64183c717d1081602182fb060a110c3d381c900d21ad407686b30aca440436e820514160cb42c5819f16a227f2196c069136e342c0038ba8840b01a435a80ed0d661e9c36e910100860bec1828443039215940a986b1040a353464a819f145628b40938587068d08168808069136e1b742218205174a001c683420580d20cb418587a70d661ad4076856502a6010c10287070a8e0fec64145478f4e01a44db86b501da1acc2b28153000e2e141fdc19f024d081617d83050886072435886af21961b7c1b78373071e0e1c23d820504e61b0c33a8bc521e2061a102c18b03120814456819f22890d164a089b3015a21ba0c2c9bf0b0e299a098c44315d104a60c08bed14d1048e56f80c7126d01a631481310a2e1abc35886730246145c35a86af01da01a42f5812903e2305439f800b198904c609884430a1e141469885468247048c09481310a2e143c2828185225606cc2a38196830b14ac1fd8653025201a439f813108860c141808547030a2aa428f834502f626f45734547824604a428b86b50d5e03b403485eb031a462c02843fb8262110c28785051a6104a609485170d5e03b435a80690bd20f0c2f581d3164614b41fd89bf06de1d7c5e243fb8252145c35780ed0d6a01a42f483c30bd6074c59181310a8e14ac1fd45478252145c35a86af01da01a42f581d30bd20f0c09884610a5620cc357851701da1ad403485e9078617ac0e9812908c2110c6344461891609ec4d443fb888631146a9418582622ab2094c185088604c4287850509fa0bec179812918b2338c24b828f091634c41a2c6b101862c5c32c8a8a830b110c66d83890a56331a091c12302531abc35885170ce204c486f4123824614ac07741238262110c2878505077a030c17d83050a5a07443588123142a147c69e8c8f17a6069432a8a228247110c17d83050a5a0744098850f0a0a0ef403486b50d660c04179853f030a04a46a98c9917c2048c0d2873f143e28840bd89a4830b14fc22182fb060a074435883011312288c0bd873f0be104a609884430a1e14141de86550185048e28b86b50d5e03b403485eb03a617a41e184431aa6338c5f081a1137d03be182830105f60bcc077838f17920e2407740698a5a01a2077c44319de0e2c5eb40698252048c2ac850f0a160fec09886af0d62145c0778068828f0e243b140698a0a04c40a382fb024604a42ac844306020c140bf83510392008c1a2833702a601a48b2805280d3141427e849705e60bec14783050886072418085f100d22adc0c2846119ee2e843b18c9888c3110c3488ab31775061622188411a55051e09483010246)) (q (ReplayFast.packedGroup 6 0x213608c811b023a213406488648c931e1c3df8648946f009406b80b8946724d4063899a945f031c255899c90d3046408d811d10d2031c42c4a2d8a220c0c2ae915c934f046408d89a7122928ae04386c50e75269e28382f90ca61a345148657134d28a608c811b0cca19640c246578232046c32b8183830625fa511c3a5105e0e0440d8205063128860a7802d0ad209941fa477786060be408d811f0eed287616b85e30d45286e10b81d094330a040cb49f5833a049a3afc9f50ebd285e08981170075285650a8b9d02ae2e1a50ac15502be32ca509c1eb029928460ec85ca941f1a7c27886a2941b137c0854a0b8442026a503c42f086206ba502c3a30701280e2bd81f1033127f68bf820f18a527d61998407066927ce2b886870ced15361a1815f14b215344f6c7850e0917462e884090c21278e1a88332939f07bc0f0818a939b0e941be47098af20e0a370c19d21f204ac37087089397117426a838089c315fc34385250cee19cc89782d70bc6275a145d10b051a1604888828b09c219e24dec23f04650a2e2c0828b0e7e19e24dbc533069e14842b349b583f201c24d8c11f02360132412c2451049265e08f811d0051265608c811d1542265405588a09147046408e8aa7132e02ac45149a98c2e303a4d2c11f023201ca4d0c11f023a009a4c4c11f0232260e1f0807292d3304c30a8c0e92bb31c430a8c6c929f05543b1494d823e046408d804d06ea01ca4a4c6df06d925061228632927f332419d8b8c9273047c08c807091ef1ba48c948ed85421a020a3c09f013a051a466c34306722e4a456c2830ce522ae132814e8ea3102c3a8426184d209840a748a786b20cc20e7cca9049a30ea0e5c1cb05ee073a43dc51d18d5217e17e82f504c204dc09985290399210e10a84030c0121062eb86a288a7097c23280bb218a021a227c45309f2113a41fc05d0582040a41ec2630432050c0be44e584be1922086c4e5021920ce1d28ab8906311bc2338332837706ec0df818a904714ec0f9807105a2054240dc3e106fd0b4e19a85ed0bde15dc169481988262f7430846138c262f748ae480d8a76162c19a846906d1087610e858d0826162a3e5c53914511f2629a85668f4f1b8c3a64797829e0b3c13080208f271a8c33c475f86d20cca35cc4b10d190c060d98195032e0c0435c472189761c823a8c21b00da025a3a0c1b3036a0f02336c4d70cda1a7a39fc58105ae0b340cc472d88ea11c44f545f78b020b3c2fb472188861a3415481968e3b0dfc297882307020c6423784d5095a101c0d7471b8b020dfc888870386620cd4107c4d3041d1bde2fa85928d7306cc8bd86b90dee04e237dc1d303291b760cb8195026a04e436e82a30df51bde15186f68df70b2437bc21903151b7609c826902691b1e36987968d8705d409b46b9836645ec13481388d6f1bdc3b044138826184235ac53903ea0542359c4b5035d0efe09a82ab026d0eee1df850307751ac6153804a8d5f0cec18744e189c2346a352c17102951a562b0817e8cbb07ac2bd85390c5318a436c465b8562062a323c199054a06521d0c1df044e0532107c469041d0a161428196869b0e841a681ae8c871604320c53b033218a60a68195058e098c2fd45fd8b02065a2fdc21f054a062a2fcc14d029614642fbc2c7033117c66158b7f0bd7047c08e8169004d173608f81190b8707ac038458d8812176410e86108b1714ec198458989f6140c249456d8a3214542dc85b3081e18422acc4130c150ec628b851906a21ea418d833306620ec4202846709b606ba2a9c38906dd151e16584d90215144e0458451009a143e15791648a17026c10d81948a0b11ac32844fd88ce1132278c5770a62111a248c4eb09de13c432c82bd16c9038e25591a9220e1c8c34180e304f6069a169c4dd05a61a7a22ec3a32191110e15885af0d190ffe121823287eb11e406043478b321734307432da2ba183c34685530aee111a184c72d04710ab6156851b0aee1a32182c3b306310c060ca82c9032d0bee29886050bd90bce028804d0442026212cc571225900860108c5484930084124420f804224fa102c021130506be0108512831700841844069804206540a68151035e098c184402180422b0c2be80690c850616091899c83070324489414794060c42076c54d1532164a021c3e1070500860108c430c2e313a010c6b30d62008402180ed22ea2d6a076c6b30042010c35a814722ee161c8ba8b5480d71344162916a808745dc0a38a950c82010c21c8d3680872afc21a8b79008603b419a9177028e2a542659101071a0e3c1c380210d661ac4352850f09fa1e1c3c187dd0d8a1a5434b85bd05be0b1416183ef00aa0214035858714fe01b4421406b8d6a1acc4d0806b107d051e8be804301da142c27e8c610a1e141422181470e3a0eda0a3c02122ee2afc0218069088603b435a86b30d620c1417d8b1b164211742c481c9136a326c0a385650ac6191c0a983370ec633da0a3cabf05f60c14221917700421ad43598b1b08ba07244da8c9b0d622c842c4804300d2051c3d48cf71a921c6c2fa87631ab6055c39f8cc4828f0bec182844322ee008435a86b3163611740e48abf00d203b4180817f139a44bc6a48bb102be326a010c021028e01a435986b10d5e141427e849321b219d20a3cabf175904c64938987018e) (ReplayFast.packedGroup 6 0x47c413811912f20bfc08782f90a0e0c0c10a840301fe048c34680f901720a6414e80d901ba2a1450490f70c4a005400c89bb025a268c0bf81c90a6a44ba07cc11d111e047c413811912f2046c16280fb01ee0b0415f891508a6293c5478a3f002a006441e89ba817303e420182150e6a0ba406d80df018a301401280f5017103e610a80f881ff0854232825f05421d5407cc0ff01fa03e417480c5180a28da3aac2a10956100c10a846504be1cd427a80fb01ee1b2401280d70ea9058e2778145023a223c08d811f104e04644bc89a71336058c12d825713762a145168a6115b6245420184d1023a223c08d890d023225e408786210c3e2b4409184a508be2ef2277c145023225e44d3811b0a220c0c35686a70d522dec56d89150246199c307915d0b9e111a0b1c1451456266c0b1811d111e046c486811f104e04644bc89a7021e0ba439b8c05235224d44dd80190efa13bc5684935828a28ac4cd8163023e209c4d38a2d126a100c56d4a2b823225e408d82c5060d266e08d8145121a04644bc829905422a1430f8122926b0474447811b121a04644bc810f05d21cdc60291a909de2b44252845f013e1cd407c80b891ef301406284630f7913be30e812309561a020b1c11f104e084410a89bb145a2b6a0a2c9a7023e04640878869028a031c14a880b02c613bc275845f08c611944c78985133615942c387150c7e084410a894711ee266238ac11904ae18844b0458782321f4c30e89348acb046408d82bd060f298448a416382320514063811f10160a5443489a702360c1c4a380190422096c2b28915145626642018a611336150c0b1808918361b5a0b1c25b0422006408c811b05f20c0c018803301ae04a405e81d10dd6048438a816283bb096c108801905d2077406285869457047c08c880b021e1444181860f0baa0d1c4c6807712b60fdc58482b916e228aa2b2c86904b6047c08c80c71016084400c8295021e144418186a7057a077431f82e901ae1f7c062808909d2100c34c89990b7a183a183c119028a031c43489a70aca0c1c12f825713362584516899914c7046408d80c714c2245408f880b08060a5428682ff021e187c3288a2f133a19d429f8d5d0d021f3c3e885bb0f0e1a4c4214a618a1a13fc17f82f1141f283c3284307828a031c08c811b060e0ae415b82bd12b6259c48a8937828624dc48185dd09fe0bc433b869e920713fc18182f1120524de27f82f90a0e0bc43468667147e298435149038d4207e4266c57f0ced0d1e28883030bae183a183c145018e159408f81191016269c087811b05f214442838303060e083410482150252256c4cc83470c1e23dc2de85d90bae26144c689150cf21004266868d0d3228bc4814307828a031c08c830712c221a408f880b021e159414a91930dd218fc3e989370c4e297c4c74307821e05140638565052a464c3748869013a0c1c05e4a5f813e005c05e4937828a0a5406389a7023228bc49ac681133923de28883030abe45723dec01b08021a5605e858781ae02222b2c1190d5a1aac4cc8a2d13350c1e0a28119018e21a408f8017101508ee2be851a828b21a417f811f0232043c08d8303118a1fec15d8587126e051430f861d11fa24b414882570142117c5b981dd11b228b4499821523261ba439780bd0476005400d81210d2a24720eec019042223dc05e41458a0e0be408d8587126e1a3408c88c50576047c3fd88690a220c0c49a825f08ca15948ae8933042a100c52f866703ba0a4c14888e711fa189428d814511b200642a1864b0f7a091436281d1006202220a2c2ff05f20c0c09681c902f605140cc41dd8236047c3fd821508ca097c355810f0c7e1b6c3e083070c9613942a184ff05e21a8c2de811b11b2047c3fd82150232231417f86391202298447a805d03ba04ec1294a6185fe0c0c2f18143218205ea52fc11b023e1fec18185110b0e24dc434893504be11942b2915d12660854355850705f21a3408c88c50576269c0878679122a15fc2bb84d114b209d431f87df18f5296666e8cd50bea33622b2c11b126a1aac28382f90d1a046446282bb023e1fec0878511060614fc278851f0c96183c3e08933042a18fc149829111ce23f451f86790a3215fc5948564947f13fc1788a0e8b0f046408d88c50576047c3fd88690a2219ec14b8a3f126a097c2328a590cea161c29f8a5f041a082410a88e711ea24cc2eb8c2094bf119412f86a9021e45222c3c67b04be119452c86750d52046c08f87fb09fe043c288830305e245744998215080618fc2c390fd0e1316f435145878fa619ec33a89a70cfe046c181851122ba24cc2a0891d0fa604644d3858702621a0428684ff0236144428382f1094624b418a86a3076e0d8c1ef870894b31aa408d811f0ff6046446289a709fe043c288830305e2354434f891509a2296429f915d126608542fa8b9494b3046c354811f0ff6043c52c8933042a452252cc1190236231426885110606183c2de869918361f6a51fc67b10d2143417f8a3f0cea29643284a5d8c4224b252cc9a70236047c3fd8a51175e006c00c891d0ac22362528c11f023a265c2b08026948300bc00c8bae947f19ec27f82f10d461a7c2bb8676934f13fc17886530d3e269a324c10f0c9128e608f8119100208544bd49118232046c4be80c91221060e08c811b0305))) (q (q (ReplayFast.packedGroup 6 0x1f7c34c85c1116607f402a802500620ef40e688bd006e04a207fc0f90236046427f82f1098a2454351811b01f203dc06580cd0232130c45f84c5122a141c2f080ff052e0a4446588b50c4a0ab207fc0f701f2033406581190236131448a84c3117e179c45982b90b7a047442484c111862984464825f023e1fcc07d88c70806085408790fd0a8222ec194834681f703e407b80cb019a046408d85110606183c07d84c5098624542ea88be81f703e407b80cd0196048c07d811902361444181860f22ba03fc4658297093e1aa44d3810f1779048e08c811d0236212423184651176048c46440fb81ee046407c80cd0196046c28883030c1e457407f88cb052e1aa42de811f0fe6047442489a7021e13a41fb8401117e22ec0a285d90246245445988c9057a082412f8b9481ef03e44d3811f0232043c08d82f90a22141c181884d01ee22e440082c101f6244412f829b09d2100c1fb840112f625cc4b7860f028a176419685bd122a254c0c182c304120a845ca429b823203dc07c884d023622e407d891108ca0b04250810f0536245426283078f0e1efc31b84e4853713fc17886a3058203e442680fb1222119408c811b01ee22e4250810f060e1e1c3df825f0a220c0c14d915d0a7e192a14dc11901ee11fc4b985bd058203e442680fb1222119408d88b90942043c18384f50dde1b2439e876b0f0e1eb412f811f1002143417f8511060625ec51c829b0c021ef4224854312de00544a1817f06d20d9c297831f0a6e0f5403089530bba146a23fc5bd058203e442680fb1222119408c811b01ee22e4250810f060e13d437786c90f0e1eb412f811f1002143417f8511060605142ed85e112f628e414d86010f7a150c4b789430892116e00a817f22260da2224c6ef0d921a52183c0f901f6244408c80f70982120c261897712e605144bd830702c60d1c08c832907be25bc2a08d1c868f143427f8448860f13fc17886a3053714fc07b811901f2213407d891108ca097c08d88b90942269c07f818305421d520a2c5110606175430740fb8582046407b80f90236051414d80fb098a0c1a160c11901ee046c28883030d5a1a9c4bd8915147e457214dc11901ee046c07c884d134e143417f845f08b6118c4ba897712de298448a829b0ca2048c51c811912f629840a2811f100213fc288830305e2047429f85611286006412d80890dae031438987ad02c2180409d85bd0b8216fc4a9897303f20ca41f585810cf2009c5d7429b8232047c400811b117214442838031006a465c4b841238a220c0c09141458232047c40085110606100c200897b12de048e2ad915c81f703e408c811b01ee22e4250810f0f0e13d43e886ef01f2046408d80f71172128442689a70232047c400811b117223b44bf861d0c3e25d44af825714bd03de07c884d023e0464087811b05f2141c06484c70fee03ec48a86a70246243c20180f70d1a19e42be81451222187430f890b11f6126c22f80a10efe30748a384870855051628382f901ee1a3407d86790afa145c28c811f023603e406487f70246243c2018119122a1a9c263884d0a22097c23282c1068e1504482829b023603e40648123121e046407d89150c6e05121a3c10f1a3a192c23f89208583191408f811b0fee243c201810f0a22141c29f85630c961efc3c3829b893a126c48390e1121503de07b811f023603e406487f70246243c201811901f6245435384c7109a269c08781830cea127c6a88d590bea351c14d891104be11944e8429b823e046c3fb8a51175e006c00c89050ac2233a07bc11f023603e406487f70246243c201811901f6245435380f7098e21344d3810f05f2141c2de86990fba0afc3468183093e1e1c232829b12210afe2bb867885371f648d487dd021e046c24f86810f0e0a6c22f88fb0c42242a091c119023603ec48a80f7023e03e406487f7098e21344d3851106060474307915d0b7a14fc07f86990cea1f6c8a78123122228b42ad8a41119d048e12f84650c9503ee08f811b01f203243fb89a70232144418180fb121e183c8ae83470baa23bc03b805d09e2304a07dc0f90a1a13fc17f82f101f6058c0918a0f1221048e08f811b01921fdc477805d08061ab4263884d021e1194091873d0dfe02a441f41238236047c08c82f90a0e127c23e89130d1a199c09185e100ee2ffa0b1c4ff05e21a8a07dc0f909fe0bc407d86a2828b03e4426846504be047c08d80c90fee100c35684c70c9103ee08f811b01921fdc263884d0b7a17742f185e71212017c09180fb14c2244207dc46501f5048e08d849f0936244c540890a81f7047c08d87f708060854356850d021e14443c3873d09ea1eb43b586c90c020f54043853f0a820c7c00a8367120903de08f811b01f203243fb884d02320b7c16280fb01ee0b0415f891511de23fc1a38a61121e24442018453003224dc46740f98232046c0a2897901f22b6c09182c5058224541a38a4e8247046c0a2890d023225e4288830301f22b6c307915d01fe048c15084ab0b7a0474447816315ba119412f84ef023e209c4d3810f099e245426886990fba1f7c3c3863f07ee082456485d9149d133e28883030c1e047c413811912f2043c1a385d5149e2b2410484cf07ee1cd23aac7b70c9503fe17c850709e21a3207cc11d028a223c0b18add08ca097c277811b121a) (ReplayFast.packedGroup 6 0x16ec3e99107180a23dc4c280d903ba037406f8735145e12a406d84a5026202f44c785a3002a0c5430083690a7e197a06fc3d50172031c08c8947130a047c4058295004a1614288830309ce037c2ff86010abe184407181850d0601842ea85d716122632071c11f02320f5405c80c710160a5443480250b0a046c2d285a30252261c01981a901ca051c1cc40df89ce015408c83d50172031c08f880b004a161427f811b0a220bc42de83d1131a0fbc1f8836b0ae60ca4195899309962454350867708c6261c01a839681bb043c05c82950e6e036431f87d30e7616ec362811f02320f54063880b004a161427f811b05e2037c04284e7006600d409481310b5e169c0c286010d060b0432980610b7a1a8206cc11f02320f5405c80c710160a54012858502360ff420181310c02168c2d38185025200cc07140b987aa009408f8119021e046c2888303023a25e4447882701b2037414e84ef0d56119429289f304ea245416280b915b60b9c29f86110ade192c56485d10a35192e08783d5023225e408f8827023a223c14e84ef0d56119406e80d9023600944f98275122a0b1405c8adb09a216141fb805f01be083450485a5030a12ac3c38d4081bf1cec39a86c501be02122edc4ab0d090b9e35585850f1a192c56f87c10b4a18fc1068a08853b0f5451580dd01b2047c413811d111e04644bc80250b0a043c08d89f304ea2454353829d15b6085405c863f09d6117c3e98ad10d0a187456f429d8232046c1ea802513e609d42ed891481bb036408f8827023a223c08c897907aa00942c2810f02360b9c12f825709de2a14530891509a2187c310818515a212ac22f809f0d0a1be43e88033006a1e1c50481310806169c56d40d987aa009417082e3053a037414c80d9054228245428adf0b4a2b6c34a811f104e100c08e888f21ee117c2328ad10c4213ba34aca09004a1674542811f104e047444782ff0606005400c801b13762aec348c12d0aae05fa333c68507fa2b8232fc21508064372324c11b023e1fec48683d5004a083410a88e70b4a18022ecc5a30cad020608c811b07aa00944f986490856032413a8915098a1a9c08f880109422134087861d0c3e25d44af845f013e095c040442b87aa1924426802513e6161408f8119021e046c3fb88b904ea131c48a86a70bb2187430f890b11f6126c22f825701420206613848b09123074215857305361dec8a38bb50dde1dfc04080bc8bb3046408d88b9058a131c08f87f7109a143417f811d0306195c24f867d0f8e1f3c3ea85bb0d3216f4328853f1392243c2ae855b0bb2233a324c02513e60f542c2850d05fe047c08c811b023a032c06687f3109209d448a8665098a0af432488cb052e19fc3e387cf0faa16ec34c85bd0ca214fc4e488c70aba156c2ec88ae8c93046408e811b1092187430f88c1116a18960508c268c03046408d8933018e26622e9c11902360f5427f82f10d3e245428682ff0ca221a4012811f023a18142ae855b005e17742e98019003e20b22eec1190236236406389468bb7143417f8651023e209c08e888f004a18142ae855b1376176601780190ba72ebc5d58691174d16a62b78a5289df0f542778adc830b0f5408c811b030913be08c811b1465133e1b18028898300942b886770cf213fc178846308ff14e435144638ae216a222dc531159d0f5601289f312b90d1e2b7887a865b0c0c17881f70a7207f2161c51106060bc42e986110a6a07e2160c2150bfd0afe10a84030f610ab62b9829b87520e0213ac4ff05e21a7a091c11f0236012a07fc1770269009601282f918da0bfc18182f10c2e312207dc3c701f307544df40f7848a04e203bc3cd03b226fa030c0610cbe19644cf4061930225e2012c11902360be428389a701f203dc06680cb01fe00942de8061122a0afc15e868d0d32232c3ec849f052e29d2030c0250b7a03fc08d80f901ee033408f811901961fcc07d88c708061ab408782f90a0e048c030807710861eb43c3849f0936232c460868d0cce2a0203bc0f901ee0334065802501fe046c08c80fb118e14fc03081230236047c08c87f308060854356811d1092143427f82ff05e21a7c32885771192097c2a08543117622bc13a80770536127c24d88cb1502230214dc1230236047c08c87f308060854356810f0f061b14004808684eb143417f85110606116a03bc11b023e04643f9811d1092043c288850701761bac37486c50f02022424e849b006222f48cb88c080c3046c08f81190fe614dc29c85e30bc222cc03b88bf00c205165fb801317d5009627f82f10d46009428c811b01f203dc0668119019603ec46389a70cf235446ac85f51a8e14d42998cc30026344a091c11b02320474424846514c22322012c0ff023603e407b80cd023e046406587f301f6231c20182150d5a047442489a7021e0094465849f052e1a043e8878708be119446088c90c42298445a891504ae1242012c0ff023603e407b80cd023e046406587f301f6231c20182150d5a0474424810f05f2141c34680250c3e189c31288c91182146c897825f08ca126c33387810f0e24548a782bd0c960ba429f827514b1009628382f90d1a03fc08d80f901ee033408f811901961fcc07d88c7042a1ab408e8849134e043c288830305e222d4148825702c6245433c82bd0afa15fc174863f018a)) (q (ReplayFast.packedGroup 6 0x1fe00d840100c3112427a405f80fe00541ea805f01920464065897d094200942c2811b0a220c0c4f98275010224540c184c50cae0a8434287c70faa018416f8a390d3215742de861080c3017c1ea80150196032408c897d0102060c15084a1004a161434287cf0b7601fc08f88010a1a0bfc328853f0aba0184301897a80ff00541ea805f01920464065897d023a219408f8801094200942c2894304b60064040818305421a143e686e90e5e1df44ba862112be027411c4061880610044bd855b12dd017e00a83d50856046408d8911019a232200ac3d50a1a0bfc08f811b00c224343fd805f0422085446c8601002a13bc2ae8650802b0094030805f07aa046c486811f0ff6085430080150422236410488f505ca0464462811d10b20bfc178846500fe02ec0559169120101fe030805f0c92061408d811f0ff60834473802507aa243410a86010b4e249c25382e30b0a1b9c8d480b90d0501f607a80fd163202ea00ac11b023e1fec10888d9041223d410688e7023a216417f85110606005400d807f00fa24742af817f02fa18440e181f51765017e08c811b00c2231408e8859023e1fec48683d5004a0bfc1818085018a03d404482e105260a4447388fd0b3a187c277846500be02ec00a801900362364348891c80bf009408d8061010a031402a8119118a047c3fd805d11ea017c49580dd121a022414888fd0c3e13bc1ea829311ce1694300891501be03f404182bb0b0a1b9437587d50b76038c30185430bb9022608c811b07aa00940308085018a0154462811f0ff6017447a805f1256037448a86a701ea243415d811d10b2043c06c80e509de02248c986e90176117c30e892c81cb119412f919481bb13fc28882f10bce287435083ef08c615c41c040d981be046c0308119118a047c3fd80c500ba23d41ea80fd00aa021448682bb023a216401284ff05fe043c18180150032006c46c891d01b213bc355825f0db6464c3ea914f01ba15c40718915143a155c871817e81c7046c18182f10d2e1a6431e85bd1202050c0ff40df8236018408c83d501be2432062c11b00c224341ea8119018a037e32982750cc62452062c11b00c2047442c811f0ff6005c06240dd823a046c030885901b213bc232811907aa09d427286371229036608e811b00c2216401289f30c3e187447e8625125903160428083023601844868119118a0aec08f87fb004a043c04380c501b213bc044861f13e623f45bd829105d1036608d811f00c21fec0418119118a047442c850d09fe114c056844d1261022608e811b00c2216412b861f11f90216041811b00c2047c3fd808501b2022404340d9823a046c42c811f002e1fea044c0b9023601844868185052e00942c280890da9021604286750232046c1ea80b900c2231407a8c50811346a433f4085823604641ea81850112129c0988061118a047c3fd84ff05e2021449580d900ba23d42f3890309821a8206cc0610236021449581850112128c496811907aa129c09884e7121a0a5c3548083118a0aec08e8859023e1fec0878a6109de097c39d82e90d8a1c040438103002a006c056891d12620ca44d74085823601840c28089094624b408c83d5094e04c4273890d052e1aa404188c50576047442c811f0ff6043c02f8a6109de097c39d86c50eda021c0428015003600c448e8965135e0dac18f83d28113061404480b98ca613fc178811902360f540c28061121a196434f89148113046c030890d052e1aa40418119118a0aec08e885907aa00942c2810f0d061f443e9863f04be095c27788fd14c22454268878708be2972041c11b00c2243408c88c50576047442c811f0ff60f540128585021e0c0c27984ed07fa100c1fb81310c0224ac2d385970b46061447580830d061f4c31f825b04be2364277855d0ba2294a041c3d509fe046408d82f10ca6196448a85d50d4101861ea80250b0a047c08c80b910d2031c405806101ba036416e82790aca13bc2328089030a28bc3a987cd0f9e1ba436280df017a02ec06b80090105037e1ea80b9018e046408f880b10d2018406e80d905ba00942c28279011228bc0c287530fa223dc4c287cf0b760ae44ad82b712ce005400c8947107a14fc2af89c90c0102261ea80b910d2031c03080dd01b2159427784650232046c15e89150572256c15b896704ee047c4058295004a161427f810f0a22037c3008403011204a42d78987006a12a407187ad018a1d9c3c38085072e0f2c02a836b131a179c1f740e3823e0464405840309fe0bc438482c08113100c01981a70e4e1c8c06287a50112180c00a80190a7e20f44a340df89fe0bc442040dd823e04641ea80b9018e202c012811b0d5a1aa4300899d0b4616944c38053006a2dba030c11f02320f5405c80c71016009427f811b05e2083410482150252256c30085990b4a018406dc5d70cee1a82030c11f02320f5405c80c71016085430080250236083409485a7130e00d42d281850b421664104895b0cea01845ef898b0586146a06cc11907aa02e4063829510d2043c08d80d909d6117c232898f09de298438a89150c7e161c30e8a2881b304641ea80b9018e21a408d80d904be095c277896114c2245430f86751452174c531860081b3047c08c83d50172031c405829510d200942c2850d021e046c288873b0c7e1cdc17487250eca) (ReplayFast.packedGroup 6 0x10ca1a6c4f70a02112a194c04b009e12f48b24309876a06ba183c2b7035e0f5c1bf4305880a0eda17dc38306fe134c257849485d30f7415b42e786b200b2172c19f144d06b614381ac85c704ac2ca82e18f161c1a16fc19705be459c1db805085bf065c8b380510822012a16ec5170a2a0b4c0f681e302a20664163818a856f0e7c15b42db858e0b245f842d989b20422169c1ed0c8d06b614081ad03be062a0d6c281032a06b40c542d1890e0dc2162c17300590b0e1ef838313fa0dfa160c4ad096a0e0215fc19b0df50af61ac8332853b0a7473d407d836e01f215bc3a7035d0a760cf8e948537083c1c141e3835a078c0ca40698aea01a2149c2970611017e131805e8223045c15f406b822201aa142c533166d02e629480b884f314dc1694275852e124212fc34b069908e63208bf080c31014030421584c6217a108c3a3139508360f485f88413282c28541dd8c862fc2070c6a901c101fe293807e8353100c16041a7895623b20c2c5731409060e296894082c715bc17d414784ca0302098c65d0d6904a626984fc821f12ac3a9410d8b020e02081c2d1141903f629988a681cb14a486940e385b2043206fc53b06650376293830481b709c41fa40d9859a19b2064c4bb088503162c08198817b14bc18c40b9836a04e2044c3430621021e13680c0810b102c04b40838a120f02040c2b1096e1a3203fc3a30f5101f62bf828480c3101c59f405f859e094a012c21703ed006e28c851507360c64203837e802f13fc17885310d45005627f811902360bc4012858507aa005400b80cb019a018448a807d0036139c27484c3117e017c46582970d061f3c2dd807f0d4215c433b407f8236047c08c87f30b7a175416088c680bf046408d83d500c2245400a8017019a032c012807d0036130c45f8081090613a4273805f023a212412f811f0fe61aac2c2810f04ea15c4231851b117a16ac0948053006e2f341cb85fd0ed22f0c13b807e810313fc17885e10d4501f632982748037046408d83d500c2245402f8015002e032c08e80cd1092119408f87f30d5600942c284ff021e0bc403e82db057222cc042801b11961a0c3e8878707fa100c45e88c70b2e036a00dc02500be1aac1ea8015002e032c0668119023a046c424846500fa0b6c0308915056e22dc15c88b3010a021c394827705be047c3f9858509fe043c178801b0f0616ec04088bd0112020c0944089806e069a040c01b0b0a046408d85a30b3616bc04088c6810b046408d849f093a126c46588bd1182166c0b185e31501020608d811f02321fcc18182f1010217fc45785bd0286065c0fc407d8232046c1ea8061122a017c00a801701960474066884908ca047c3f986ab004a161427f82f100fa1ebc04281290526083404384ed093e127446588bd0b46231c38485fe810f1f4c2c28119021e046c27a86830036232a042c11b023e04643f9810f010a13d41fe8403117a169c46340858232046c042407d80be0f5400a80170196046408e811b019a212412f811f0fe61aac012810f00fe04a403e8085893e127446585af117901f61ea811b0232005400b80cd021e017c35580cb023e1fcc08e884904be01fc0948061122a1194012858509fe0bc403e88cb010716944638709057d01fe149820d0c7d01f602f83d5002a005c0658119023a046c066884904be119408f87f30d5600942c2810f052e1a0c31f87d1042a08343c388c702520ff42d388bc80c3017c1ea8015002e032c08c811d02360334424825f08ca047c3f986ab004a16140878665098a0af403088cb093e0a5c34187d10fa61e1c31f83fd0806083445e88c70b4e04a2030c017057a0054262866500be0f540658119023a046c066884904be047c3f986ab004a1614286810f0a22018424e849b117a23042d185af118e04a410a82930cbe18fc29f85410fbe22ec34c8697062a16fc31d8363117e0ca44614061804a0f5400a80170196033400d82bd098a199402f8119023a046c42484650d56043c39e87d518f5006e08d811f02321fcc1fe8403117a168c463401780be1aac00a83d5004a161408f8119021e046c426846504be27cc03e80c90942200413a8915098a005c00d840100fe01843c382e3041a1f4434281290b4a060a00bc0150232046c1ea802513e601f40648275122a131408f88010942017c42684650d56043c00b83fd060d005e00a83d500fa032408c896f0236009429289f304ea245426284a100be213412f84650d5616142868511060625c400b8083061601842cb85a303061e3429f8363222a1842030c119023e2004087897b1472100c03040838232046c1ea802513e6005403e80c904ea245408f88010942017c426825f08ca0bfc17c830305e2020c4ba831519ea122c32b8ce90b3616bc14d812900662f22041c09f017a10b48a386e6802f046408f8017100101f61ea8015109a047c08d87f7002e046408d83d5004a27cc13a8915002a22e4263811f0fee017c426825f08ca1aac2c2810f010a021c487807d05c6083447085a70b4a241c333818280fb046c087884d023e1fdc08c88b9098e021c48782c500fa0ff404185d9120d021e10a840300f902161ea802513e60054240847d1a7101f603e84f50d92021a041c11f02361fdc2c2810f09da0ff448385a70b4623ac0c1863f0fa61a0a040c5431391))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13140088dfd084a383c19c83110e8a1d3c3a4877304fa10fc70840a58a3e145c27980110a62109427a833906221d143a3874d0e921d3c37886e30ee60034009800704fa029405dcf031c9a130c78040a5883e035c87c9103014a0a4412b80ba84fb0ed419340bb81ae186421b841f0176033c88186e505761cc413e44f5801a004c27a8f3c8a6300340098eab1c86130c75444f3898a0044006801309e6381a285c027127a00b2169c5170a2a0b4a25bcf4b096e3dda27ec9f913e913d679684c31cb113ce6f784c31c0912de19c84b689df0e5460c44ed9c96130c76b42d383da0b4c0ca814d043e0742275c46f08e6030a274c439070504ce0be813289cf0e9c24a43d380260f4a0f1c51703c6147c296851505ba07b408e811f0a1a133c0a844e5833e28021d3c3a7070212cc0284445888a0e0a26cc22502a1131629684c489a3022c01344cb8c2e3de2263c6171d81131618f800d00dd130e2e684bb8a2e14540f586291041127619c8dae888b280c0f8854700f105460a6815104c605fa1e9c0111e550e7e1a1815f0ec50b86014828b804e0cdc0a9876283cf0b842c9404f809e01341578048834f022c1c0839f0a2501be1e981a703ce01bc28f852b0a4a0a2c221c4a11ea90a2e18b84430516000c756428b8516000c783428b890e000c7a18f5705163d62221cdbf1afe367c2248dce862f372c0018f5285171094221808880df069c28b83170a3e14ac292806e83cf0f4c0d3828b062e12641e981a705160c5c28f852b0a4a12ec2228011000e35dc6c38d8b1b26079c243842507120c9424e44c18c2e3722222c5170022363c7578f631e8a3d940af833d084a11140cd819f0c323ce415f8f6a897712ec0088eff1b123c7c78c8f21090e110c53944bb80223c6a25bc42506210c5e22584f709f613e428984a7062e0d8c28e83b6894f022c253428b834e145c145851f0a56149403784988963066c15fc28d032d0a2e29283c3034e145c28f852b00de001c0f3c0111b26362c6bb8d8f1b0e29941c4848712921d1a037c08b00de079c03884e302160bac17781c90651079e0458305080a0edc280828b06c607d40f380c3168200aa037c2bf09c6042c165806f0331129e0618087810e00aa182c08b169e114215fc08b00e207c414583050a250a2e27b850307d5069e28b81a7057e3d541458383087212860018dcc851712040d382bf1eaa14541f1828b208a1494843819f0006003c6e690190116289c1278251021601c40a180c18182009a145c2bf034e145c145908d08c7185484542bf834e145c15f83830872126221dcf470006370215fc2bf034e120421d852b094110ee292843b07ca0f8c28b85150026004424c8f6f1e763cac231819f144e08c41288792887714941f2851f094e145c21d8381070a00447b68f6f1e7630642fa819f09532a5c3a3443b87c610ec0458498894f00447b84499800e00446c842bf834e145c15f8499105e12860088f46893f41ec30a9078857f069c24085170616126456a838306fe0afc1c283a70e42125427c84d908660404039808b008e065c117851f0c5e191421e833918321d143c2854f02ae057c6da4499834e145c145845f0907185423bc0111ee5117e0088f74887b42bc30a90ac88770dd424a839f896601320d3c52b073e069c1a644398116112c26c8072869b185c83541a7873e069c30c851706fe0e9c1c1834d091e112c30b8f5d07f3000c6e8434d892a0d3426c8200869b3d7c0018dd2857f0dfc23b8382834f18641cf84810c2e147c29283e5034e0afc1e1909b07f23ab47ac8f5b1e6e10942fa819f069a15342318d8c87f3147c15f83f90a4a424a1fcc3e50786000c6e8846307f2109477343f9a12e0d362fa845e857f185c84741a787ca0f8c1ec85250a56147c28b828b034e4242145c07d051a442c0cb806d009201341ba828a834f182c1e18517212a344468a8f5f1dd2426421285f5034e0e041c283130e8a1d1c3cd878b22a60afc2c941a786ea125424c850105820d3425984b106c62c3c5a1892f168e2bd41fc843d08722b840d3439f8a56120430b843b073e1242220c5930a8a049a1cfc51706fe0e7c1c2838308f6186430b8483088230643a3874d219600442928f7b0e1a3cfc0cf8a71030e36540e990f28883147c7bc851f0881120e292851f0a2e1454241849f067230643a287470f0a1e2c0088f7d1ef617d4599859302a6055c0cd8a13032e0a34799449f9ef2110677c8441084a1276189876f084110ee295843b0937185c248c0111e9d10ee30b843b084a004475b443b87ca0f0c30c86170a4a00447bd851f1efa3de419c85f506221d143a787850f360c9c599854922a6171c21b843b02ba1ed2241c5250a3e145c28a81f103c645742f64477891e11da240c45308fb3fb40088f1c88ef0a3488581ef032e042c023807288a7114c232c6171fe9118e1ba848d0a25117e28b8381070a0c4c3a287470f361e2c22f44538c2e114a22fc5c70d1e163a229c0111e45112e04590f300e60b5616a810a8893121c532844387122db43a343d387a610ae74583fd8022395a1fbc15316650fd674183d58c2e3a221e9c61707a23a321dac3c307690f4630b80111cb50b7628a81ed05ba0f2e1278150876b0e0c23d84208093459402484b30701030605f80c1073311dc015439788ce) (ReplayFast.packedGroup 6 0x12147cf8fa30a3e3e7400185f51b36164c2c7819b034a19ec709867701160a0c194450f833e27ea222c52d0092185c222800f204d111602486171ff20a4c02484cd0c2e147c28a80091d22109422284d90c321614185851700063edc828819f01c6289c1188e3521522d4c6ec8689063e144c89284a6899b00242878389052629943a386df05a21d243b9878b0c32185c21280a50a2a3ecc1b6847b1cc6130c266800f1f29133628b84cc86db0db452a84208a1f012430b800f204e130c7484445814a3eb40378feb1c56078e0d280e2819b3f6c2ea8f82809314b406684ed0012185c73680cd00120a4c30b81e309da10940cf80491cc637ec071c39501ae151c18940498a3e0a4c06680090092185c30c81e30b0a1ddc0cf8517061616ac222800f09da0c9c21285151d3a000c2fa8e751d4635cc513820f01c60ba41eb83570c160ccc4c888090152227a222c4ed1d41078e02484ed1d0103360248293084a0294004806f0c2e03340f18f850b7e3f6470b8ff301ae17d41ca81a10889078e05281e30b46412c7cb8e230bea035c1ca81a5088b164c363804083c702940cf8e31072a0c4c3a38fb30d9a4352066c5850616029428b85151d1a0f941c1837f095e0f0427d840f082212542f480730d3a042a024c52d05261094222800903c613b418583270b0a145c28a851f0b42185c30c80cd1d4217742fa850f057e0a3488580e3042e184c0ff8ad313220bac06380491435143e276800f1ced0126024892e819b185c2d0851f052613b41858327084a161428b83a11d4217742fa85f9057e0a340718ad3132203340638b45125e123428745f98c32185c2768ea28bbb147c74e444583c613b400486171cc5078e29681e30526109430b800900de029428f84450bba003c80e8fd31c3617d41ca81a50bcf12a418945dd801e406a222c0a509863a320f1c52d0b0a0c2c0f180a50a2e1114004800f1cdd175628a8389090e0b443ab875d0e861dcc186c30d16c21082276c5170a2a12da149c52d052614c2263c23f004110de139867b158d0a4e14983890bba10dc26382d10eae185c220819f1db911063a1830f0f1e43d4220443785260e242ee8517001210dc16887570c32003c87a87430f1e0c3c27682bf0336110221bc0090302003c21b45d38f16174a298c6171d990ba6174848f091a0c1a149c2930a62185c7764531801e175428b8515182e00242988e468bab145c2ea80090c2e39222f1c6171db90a4e05286171dcd0586149871102c1177628f86171df1133615f828d099a17660cd8a7689b30fa40fa87cb0bb2136403a45d987d207d43e5807500460cc2174c38305d20e022ebc3e109d112de40d83e1131212da2eac9890649040e31a81f50d6a0fa4081807885a70b7461c82d2841f0e0c107837e8ba7164433d862e83e30fa4501863503e201e41658a0c8b7f147c7f745ab87be0b0c1bf85070b4b14443bb83c08b47147c823444587ca11120f1c2dd05a614440f145a18a2e14541ef82c3066a166e27f850d08991576327862e841f0dd42c5820f222d14c640d83e1096f1c0c1c143278a2e1454160883108650c9640d83e10b160a6c88b431f8a0214241db85128177121c87440a58a5a02ec00880a5020f14947b740a5802202ec08385250176004418f830b014a3d94787827d096e14fc2ae427d8e8e1d2436f877304f90c7e2928eb484fb10942438421064a0dca05dc0a5063e02ec0088f1d1d4e3c6c77f8487064e0dcc1b883c707120e3c037827c864f1d5c3a18a65064d13be1c790d718e60dc205dc52b01750ed6111860c81c7145c07140bb802202ec29882998c2e3d3a05dc31f05320e2405d83b509e63ac460c800d0e8e01bc36690d71c190ed61c4848706e21d5c3a18a651832147c75940bb8532161418f8f0b1d4a299405d87470e9a003478186cd21961c340378e0100260ed205dc181001a004c05d4299814a0c7c7b08eaf1e12109428f8f6306720c443a684ef0e1a003479c806f033e382c14c812a8b2f185c83742d9870a1142083c52b0a4a3d2a071c2d9020e038c33c43a18a2a0e8430642dd85ba0b4a2aec5250ab9159635883288abb147c7bb44ef802613ba2a7c39521f21e9c18944ef814a00340088e5509863ca2262c51f21390f4e7ee8fd5098639a2052c3d3014a13142a4855b0aca161c2a780130aba13bc00880d71d61157605283d30aba14b405283d31faa130c0068e688b0f14b42928ffc89df068427745658a5a14ac7f1455d8a5a3f722adc52d0a3e3fea2a7c52d1f0d15262968e1889df0e542778547966201021e9c3d3098a02940088e0d033a14c478584f30a4a3dbc27791a105330ce40ce839509de1d8c3a3825502b61b34865878b142e01040c490cd0b2a0a6406b827705261cda2a0c5250a5641d21e9c011014a0f4c79d45318a563d1a1e9c00d1cae130c1e944f58a3e414a279c51f1ed9138e81684c31d2910fe271810a886f391475e84c31d75107e1ca81a500810c9e295852d1e3109f6701852f1c11029600880a50c2e14ac7a74257834a1102052c51f04ae0294008852d0a4a0c9c21286171ef20ce418887470e9a1b34865870d00260ed477f827d1e410ed628a819d13ea061c0a981d3029a3cbc1488f00864f004415dc6171d6d09f606b81a104f90a4606b827d872a010212bc51f0a2e)) (q (ReplayFast.packedGroup 6 0x17d4005818d0b0a14541e183dd07ae0424305899100c6015c537915310721e7c3cc87a104361d2c87a86bf03fa0cfc1a083130a1e0b5c1c98c3300d62d220c6c58503f63c9c0cf81d913ee0ed45374095835a16840368049012a031e30b8f7c812b0a9c1a9800b0616161429f81ad0b420c9c0368425009214542fa86170c320da41d080951322031c38d81dd031a1d4402b8838818f046c628892f051a031c569418d8bea145438d81dd0786074c8a9879921ea1e3c0c6436980923cc21a9c1ad09da01b402482dd8c2e396a0d6c06d035a0124169c6171ed101b602484f30092145c61f806d05863dc42768e57054e17d40058f2b041e0f0c1698f3b033e07645af8a1085a7145c10783c306160a9c2fa8327009207740e991530f3e1e6436890f50f1e063470680d7083d01b602484f30a2a0a9c0248f6107221c2c2c28121061601b47b882dd1cae002c795825705a63cea16ec10303e23cac79d815707f501b629f8515054e01247b083910f2a0e242c2830b0bea164c0cd81a5033e383479d862900da0f3472b42a7854e185c29680491e450a9e024852d1e390a760008d90835b10942ea40e9995e0b0c817409589da145c28a81190e3608e41ee8cbe8093003c024404f854e03a2024c04f0092025414e82dd035a14b40278049001239a41b58181061614542c3855b0b0a0e2429f84d91ffe17d40018dad04520d4c16f85dd09ee13ec1db43538b0e16140c0854903960c261dd8c24845318342ac822902da00aa183c7c30b250b7e045844b10460f0c1a981d314950b7604a804f009200242968ff709da39a214ec52d0092013c00483d2835b14b47ea4095809e0124052852d1fd901be1d68308809f003c0d6804f00920024037836b0616145414e8095060e109c00182dd09fa157216ec5250a2a377c18f8147099a289a04ac0490012013c0378095035a0a741b581210616145c28a858507120e44385871f0f2a000c16e8031034a0eec0e5859305be3b4480580d70312238c139827b01d640cc2598a2485bf1454081850f20ae17d427a42dd8a2e0b746da900b1c3a147c0cf8187031240ac2c9859503a609cc13d85f50cf60d4c819902f0d3a19ca16ec58502420c2c28a81030a1e415c6dd8e250a3e039e073905303361bda14ec5151cf639c42928e9504af0e4427241ad809e0124004800f030201bc1b5812106161454213858507120e4428f82dd0f2a06b4261902b0bea164c0cd81a500da38720d6c79f0f2a145c7388bff0c3e08e42fa81d30b26163c2e4819b0caa0afc74d409580920024027806f0a2a16fc04a8f9b0722003c385871f0a1e3e3204ac0490012398463184bb001e3e32037c121014a01bc7d78ee51c5a0e2c30e85e921ae1b3436887070e8e1e5412b830e809f003c027406d8a2e14540cb819505be0a0428085030652022c03683690661013e024863d0012111428a81ad009e3a3c82784c52046067c5138103000642846ea85f5028e139c1ca8e32809f1614090830b0a2e145427683270b5639ec738861f053a3a5c51385f50a9a08b4128824f1ae2139c1c2804f072a37da027c51f0a2e0c2c2c281210b5613b428a804f012a07f40a681530046049c19987070a0a174a273c5150c0506b6222858502420b740d68e8f1a3212ec81141ad8616145c27683271ce22ffc30f81dd041e17d40e983c30b961e6487a878f031a37dc1ca81a50881063628b820f07ba07740ef81e9035a0e141c084e7033606dc0c6812b031608d4127823289cf0afc273463d8092002431e8121014a01bc7728e2d01ae01240528009024201bc7168e8b0a2a17a41ca81a5001e010480c86cd0da2130c383871f0a1e411231ec0a51f5e18f4730455d8a4a38e21d3c19f030d0c1e292902c835b145438d83dd0a2e164c2c7819b0cf6065c1d3822f035a157418344fd833a0e2c2fc870b0e3e13f231ec4ed1f69051e045882306a6050c015802706ae051a1a9c08b21e601c41f3810a81cf1774045831f0652012c25380e706a60eda301c4410c0518be4f68b3287230e242fc433f867e0e4418746298bea0e2428b8a4b06de074c3ab81950336110216ec2dd098607c481742dd9ce22ffc16e8e968c4b0f34844461f8a3e3a4a30ec51f2109180e38b81e70a1d180638585f98e9643ac271c7c5061d13360cd819d1c72129c045845106a61332213c5f90a4a138a1a0c341084e0c422fcc52520a917a629290868b7f14947de44458a4a427c2768e948527137c03940498a4a14b42f48049052616fc22280090bf2121c87283850716000c0078e731b6e387c182c30508a2144c04584f7009a01c4157810b05de07222fcc00f1f1d17a622280490c2e0a4c7e4848721ca0e2c1498049088a185c0048fc9090e43941c285bf0bd23a7c0018e3f0bba37a22f4c0a500de38ba2eec08b060a208c038843f21e516fe0248617001e002481b84c31d3d11160248617084a3bea149c2930012111402486170a4a429a222c0490c2e14942768e9e8527012430b8525014a424a024c52d088a0e241498a650e8e1b7c16880490b47003c2a3c6171f251336395804a809311141c4829314ca1d1c36f82d10e9a1c3486585150092143c066c6171f1101262228389052629943a386df05a21d243b9878b099a00240248425014a145c28a8f97019a397c1b6810308f6) (ReplayFast.packedGroup 6 0x6b427a80031af10c361c48049061a3aea27ac38900920c3217dc619225e3b0a11cc18d00923b3c0d680031b0106b62f581ac831b1614024830b084a0bec0c6838914ca02543a387490dbe1dcc1b6848509ea08e413081690a62040c88480091cc914c60018da484730e242128a650e8e1b7c3a4877306da121404a8049225e31c411c8fcc89eb01247ca91091f21063617d858500920c2c30b86190a3613d40c6826102d2000c6eb91091bb513d6812857720510bee27a8389084a29943a386df0e921dcc1b68485012a1614024830b0c2e3e4c2a4853104c205a417d80031b4514c6024912f05f63f1a27ac6170c3201242c2830b031a409c13081690006376211cc1ed0af608e2142c057019a0a142988056850b015c21280950c2e3fe2053c05700920a142ae800f014e146c2bc857d0c323dfa053c049014e146c2be86191e29029e02480a70a3615f430c800b1cb9029e27a83e106620cd419b8435053615f405380cb8c323ae2053c049084a186418887470e9a1d2486586e30ee610847a081d72186061c065819b154a029a2a7c54f13e2038a14dc98907c20a6c40d455d850a015c007855d1d4a3c2453287470dbe0e2421287490ee60db424290cb0092146c78a912f0aee3c0c788804903ae061c0cd80f68abb003c14280570aba01247578389061b121c05d87570eba1d0c3c78773061a108c276455d884a0254169455b8c2e3eda2accfb9225e3e62276c2450306176409c44e78a3615fc828428580ae185c1428ecc898b15fc0cc4285850a003c77f4285850a003c02b80490c3208ec7924285801e015c21280951e35015e02b82850a7614cc8158417801e3db2173c35902e605342b3802b082e330206dc17706b2036c173442989160dc2142c04900ae13142738285098a015c7b88f6d0016001472b84291b210a16262805700920a14273cf1d1eda152479542858b7a131402b858509ce3db414280051b21139e2628f1c81d303a42bc902e898b015c27684c5001e139c0248549205e00240018e71085236d2273c049001e139a2a4c16b029e08b409b44fd800636d2273c00309cd020631880810c5913b602b84ed098913d602481a289e718c43168689086513b62de85850092003c00184e7050a2e6c1fd8db489cf34b481581ad1bb9138e28d904f0afe133685286152145131602b8ffb0092003c7ea84450977000c6d6444586b205cc51040db81b615a2214c3e901f9109e1c484e287f72ee40b581370f2e04d21e9cf81001e40ea1dac67106030b3435141b3860206cc091427987d207d413c86b4875b43cc70e4261826e04d41df814f029a098410b81cd059e30e40dd43a183d608e2161c2c31ce10e4e27d8509089a0cba1a0c26b0a090ba62be82e885870024795429f8af20b0a0d3c389165d020e11a863280af015c0d385190a6e14ec041830901d1020e0d3853b01060a7c153800f0682185481842a79ee6042630a8f748107069c29d851900ae0e4c15385f50b0a012418583a11e56002473883e110360e0c1c2848f091a042400183371b6a0cbc27480828743075c00782450272066c00581871cae1c5c40d878f15f10e4e0d3853b054e0e4c8058397801e3cea1c9c53b051a0e4c8854083810611321c9c82500be447a153c2a71e39069e02b80490a3615e42be81a706d342e430a90b6834f015c024851b0afa068c0fd829f064e069c1a086151ee640c41228aed06a7000c6f143419eea40cc1228aed067f000c6f243279f8218547e1429fa002185480141fba0b2185482d41a783ae17d40078f7504f603bc0d38719104a0f0c3c28153066203b619b8b3280af015c7588eeb1d9203b429d800f1da103b6024851b01da3bcc2bb8ef70c2a3bd2076ceb1000614fc024830b0bea03b477a8d830c2a3bdc12286c30a0a18c43168689072d03b61c4804906660cd419b83c306de1d643ab87850f1e03b202bc1fb00ae0a7c29d853705f640bc184c00f1ee10bee2fa838900920914412813902a6066c2c987910f2a1e143a5854b21a219142118630853f012428d829f05f615dc18486151eea000c00782451bca2bb481943099ee6000c0078de305be40c217dc0491ee234cc001800f1bc206b4817429f871201242fa829f02120cdc19883c306de1d643ab87850f361e3c2e385930c6e317a16fc16910490a7e1c485f502120cdc19883c306de1d643ab879b0e861e3c2e390d10b26163c214829f0caa1a0430d87cc80af3c7402b853b054f003c7ea40579e3a07ec1c4853f0b0a0124185851b165e000c00780091b5a3f5473484d904523ffc2fa90010c2a400c2bf805705be022c1f3829283f707ec7fb4249a046083e0078f6083f73d84412800f204605a40eec0031ba906b612381ac8213012408441ad97b6457c10b8248834f075c8618b5d0b95063689790a882130c3c3a287470f0a1e2c07640579fba16140e583091c310126052805700923d54083c6171eb9031e1c281a6812b121c1c490e480af015c02482bb1d61015e02b804900db3c2c035c6171e25015e03580570a4a012430b8f7a80d7015c024810680af015c03680490c2e147c7bc4057835a1684036804906a60254063830b0b0a0a9c090853f0b420c9c27684250092145c28a85f50c2e1864005818d00ae0e0c19a820f06fe0bec24685a480af0124153853f09da))) (q (q (ReplayFast.packedGroup 6 0x89404c43918d0e27cc339856d06db0bbc4eb4325848a0392186c519032a07842b642fb8d0e03a20d3c62d0d86069a179c1b913160ab41d4866b0b710b9e0ea8e9685a713840cc40e98c6618b416080e88107108c04142c3a24e429a148c4d90c0a09e2142c687076a27ca12ac6870c6506d627f850d089a1d7a0d3c4710ca1029e2ba80a6831b067447c40a7836a1b7202bc0a70a76015c30a8619050a40c2074c4710865015e05380570a7603a412a903281d3015c053853b0113185c1e94057834e003c02b80a70a3214ec299818d052214dc04481210b0a402c81580e9057e17d40cd854d1b6a0b0c15f910b042e0f842eb81ef222207444eb868b11590a460d3818d001e185c05385330a7614dc28c8089201a3b5481a9039084a0afc2fa819b0bce0e1440d80091ce9069e0c680a70a6614ec29b851900ae068c0d38f6d1e763dcc2588157024e1c143c290c71ee2442c2fa81d30a9618e40a041a7814e14640c68617034e066c15f8f3e834f029c29b80570a6614ec0d186171efa3de40ab85f503ce0e540058290831b069c0078057014e14dc29d8533034e067c0c681810a320224090858506163e3481580e91da2000c2fa80091b6a39c41f0881b09d20e0c70e81cb095e03ac06b83c1081e23a20c6c617001e067c0c081210b0a3b5481a8f932072109400185f501c636e400485e71c42063473a41a780ae067c05385330a7614dc0d1800b05a63db40ab81270e0e432c0d342d3814e14ec0d1806d0c2e3adc21280e30523185c05385190112396c70880050619068e79886171e55029e04480490a3615f40d180cb014e095430a8619050b003c7b94255801e082a065c1fb0c32185c83140a78112015c0cf82550c2a18647b990310012029c5138e990e9a000c1f08de30662051c19b80cb1c75095602b819f0112012428d857d041609548198009014e289c74d874d00060f846f28331028e0cdc0658e3c84ab0224024851b0afa09241058057033e185c77e903b084a002451380e31d46000c72081471bd909267e78617064d082e15380e78c2e3e02065c395061d022602b82fb0196022428c85370a7614cc124838901ce082c0078f6d1e76055c1538f71057e17d40cd81e783ce049a105c00f033e3db42208717034f0db47b840e7871240c48178ed11e5640ac30a85f52066039c805828d057e442c0cd81d308821d5c3cc83710f561722073c389000636d42fa819f001211042c98e710e2e1d5c3ca818706de1b440e983c321ae0eb2044c0cb01123d84073800f2045039e06580890092138c04480cb1ec23bac17d8057033e13941798a270da2000c6ea8147052238ca044c0cb00ae0124044870d0d7e039c00782d3033e04fe093813f030d039e02b82fb01121c3406584270012069c07381fb050a185481883251d31039e17d80cb034e109c004805700060e443ca80890da60e24024851b024216141858577225e415c76d900b1b7639ec86b82e701ce38920d3c057084e000c1c8879501121afc38681a7071201240cf82570b26049c866812b0312061c2ca8ed1195a082c12a8235046e09cc13b867b04661ce4316853f04ce1412213c05700923cac12b82d39e7644bc1534285a0b640cc1928e9a81970bec30b80cb0a760a14813800f1ed10a1604a84250509081e0078ed48197081c00782fb01960b4a103c2fb0196185c30c8049040e139c854420780ae0bec30b80cb1ed2067c8138009144e000c7488eed1bb210940a380e31c6906361c283048197185c04a8425031a015c1c88795012a109405d875701121afc38684870c2e186402480cb000605842f1912f1df905861c4819f11f204ac0c38441024e1654103825502c1032e02b80491d52032c12b8eaa85f70bec2138449801e3c2a213c2fb07ef003c03542fb87ee0bec206c5471f190bee02b80490a760bec7da82571f3644bc19342fb8a76015c0248619081a060417d912f0ab22994004874d0e1a0c94732440d8c2e3edc30b853b00ae095c7d043f787ee151c79543f780ae012429d8f091e16095c30c84491e050db60eb83a6864b208450981eb0462054c8b8819285e73a3c0048f60814f1afc386850e81131d343b0842680af015c044853b014e185c7eb800f1e45029e053808900ae185c17984250472025429d8519064a003c8138e21000636e400485d71ce90c96798800b000a3da47088e5b061b175c6ca42f380ae185c044853b050b3b540c6c00f1d6d029e02b80890a76185c789800f1f250226053808900ae012430b861904764022053c089014e015c0c680490c2e186428d857d2075098625c82f2831b012418581ad0a36068c2be8261031a18641428003001235d2142ce5d0002365a130c3fb17720bc41818989229a07f20c6c98907c20c94198880d0afa05ae28184fb081a12541be4089814e015c2c2804906160a140c68089071205ac0d6830d0a923a947868d87084a29941a187450e8e1d243c286df0ee60db42428f15225e442413083f71e2111268978f14861b0a1402b80a709ea0222065d12f019505ae02b80a7050a02240c68ea908923c02044c18d0b0a0124185830d035a14c4130815302d605943098eaf1b1e3d8c212834301121d143c28b331b1e3d9c13c80011ca914c6024912f0c323daa186c18d1e5108e6024854e831b01240c68239061a) (ReplayFast.packedGroup 6 0x43d4189812b084629b207dcc7518f22f9c07d8c808abb047c08c8073070a1444283830b06d60edc1dc81c3037215a40cd83c307d224e40e989bf18f215742b34569823e046418182f103f201c40cd82ff060615e42ae81790ad115e663c8c9300ee2f9a2b4c4ff0a220dac1f7830305e207e417f82f90ad233745c6912317de0f340ed8155135515a62b48077174e32f45839105155515a66058b7d17d6075c56b8b068acf0bfc17c830305e22e34891893f129d15760cd82e08ab315646848bf700ee33222acc54d0a9f00345f7454d8a8e302c5f5854b83ae0f144df4547878e01dc4df81d5197913a60cd8c8509d20b8608f811d05c113a664284e9226e2e5c185850d0a220d9467c833b0ec6054c0af87c91a3913a65cb8c8505fe0c0c0bc8ca9129e0cdc1a1833b1a3a13a467c40e38a46038a298c21f02f9143e334862c8a0b458c09c81650cb5140e26d844c89eb1cb432844ed848a14b431844e98a66159a273d1630bf604e2271c16d03ca0532270c225013503fe29180fe89bf145428c85b089b308840e344ad8a5e04d2022c411008a12f41de44898d0e15c44f9867309ae12b42494307860e061a242c48509b2121c244907089b341ec245906c890b3eac7d384851f49131e2c08287227512e6128814a896316040ca44758b4e3082223c44f089a11a41984197836209040cb8517027111160b28444887f01c421f8074833307442ba819881e312fc07844458356111428b8134888b06ac0ef8194888318cc315847504d619421fdc4ad08ce134c0d743df87160dc21d6c31b0632119c35943a1874a0c621c9c6171d410c8e2998446818f14940634321882a282a188c53320090a4629b829085a715fc169416b880e05aa02fc14900bd0446356811085e715cc17940db8a66036a053c529014d0afe2bf82be842315cc10842bd8a660af2098c5cd02610c16045863507d201cc87984df05a90bee113861285bf15c4161c525226d0aee10f82b1039909f62e683a084731a1c338420b87be45fa067c47b019d06b628f81ac83c7148c1c941ad8a6a11120b0c535028f15f422340e98a6a05cc0a740e382ee04da05dc3e10669025634391348113022405d806a8113185c05d8089084a3ada044c0890c2e038c05d80951ed1022630b80e30176051c024820b084a03a404481ad04723134708824502c244e41e941ad830201242be851b0b0a3c8c0cf81e31c22058429a85391ef23df42fa800d0bce153472d8385060a3652074c0bb0c2e3cfc0a380bb0c2e01242be851b035a0a348858c4d03be07a40a483ff046608fc0c540e38112038c05d861704163da413e8425090e03a2105c0bb057503a6188832106460dcc3b8842081c702ec0a38049061603a430b80e31ef503a60a3857d01d202ec024830b0476185c75b8425035a14d47918f7b07f6031c25c8e10835b02ec04481618026068a074c0bb01d2049630b8f3e81d302ec0a3857f051a185c10540e3848a031a044c0890176041a063c57d05f502ee0088617017602247d940bb8022022402480e301d2031c04a83890176108c21287571d8e1e3c27640c7828e031c2be80e30a3202247f5800f0359038e0a380c70ae215f42bf80890c2e038c0749083090e025405d84250eae1d84007800321ea1e3c35f816081d3051c06385710c2e022484940e381120b0c76c40c78022022430b84410006374406382df1fe9031e02484410112185c258904d001e146c2138ee7084a000c6e88539212e03a484981250012067c07185f51d1a031c71840e98092051c22080890c2e12c4826851b1dce10940018dd10a7214d4185868701d2420c24390e500120e141c58e8d0b6216e41d68e3081d31a1c07483fb046a1b8471843ad84460eb430840c7818e179a25cc2350dc112c6024851b0c2e051c04484411a1a0afc146910b03d2052426382328883185c0078089203d109e80f8535211d0fee56a83a90d0e16c42dc82230ba10f4e09b813902ce06ea0d6c049202e06b40018dca876b15a4113860e872714d41fd42c3884a410c04a9048828f039c00886170c32022484d40e78c32039a092d083012a424a044c125028e146429d861700ae0b0c0a3853b0c320222161c28d0416003c169903684170b4c7bd42078d0e16c20a3c12500ae012430c8617225e146c2ba90ba824b015c30b8125028e032c7d0905f1e7e0b0c76e4147824a185c02b80490a36032c2b8905e824b051c30b853b0c320f4c09280570c2e14ec10585a3040e0b0e212853b0a32185c024830b0d0e0b0c1c2800f06261d1c3a686df0dc60b4481380e9075208d487c8e20858714cc29b85190b7216c411184130ba20e4c308412580ae185c29b853b0a66082c28c804906160aec7898f311efa3de4212868703ae00146ca82c31ed203a411a822f048a0e44791819b02ae061c88281248587146430b8049090e43941c2838b0b7216c470881bd001617443088e5b09f6112a0a3c6170c32012428d8147058615c41e942c38c2e015c105d037001e3dea0a3c0490a36185c30c82c30ae215cc1058fcf1dfa42a42128009090e000c75190e51bda0e141c581ad1c8240240a384510336289a161c0490a36185c30c80571f923bec85d8f7b084a15f41618003090e37a400490e5035a3a7c1c2838b060a38fa1d6c5030a250dce24383728133)) (q (ReplayFast.packedGroup 6 0x3c5f5800316fa17ac5f3801117ee07d417c8303023a26c45d9838b05be074460381a510ee02a427441f587e207d423a811f0232170c1f2800f076d0fc627f82f90a0e0bc4059849507e111ee23d87e489d3047c08c811b129622c401a87fe892f0f944c4801119c911fe1f28119023a21dc054894a88f7046c08e884b006a21da23ac32d12d1108e00883e4865b00241f240b3865a0052057c3e50232047405780b310cd0fc6086828e830f06740c343ed911202b455143eb825e0c0c178910b0f72442c146812f06060bc41f581ff0b36082c03143eba25e0afc097857f05f20c0c16f852d0d7a07444d88017078f2fcc0048c34825f047c08e83c7134a04bc1f5832b00510fae08f81190b860d8e1b18013001e30da1b1cc2f00223292097d12f06c60f1c08f81190b860bfc181811d004e05ec09782be86c70f1c2bf811f06c50f1e1e38989079f0a3403143c7878e001c1e743e5989a185c61f43cf986e047c08c85c3001e32921e3c11f0232170c5c4800f16fd0ede657861919850dde1e6837286d70674876406786d6019c65a436b82aa056464643658a4e16e2050c8df1096028447241db8746226a0eac535159d06d689081f4804b13fc28384930a1a00940fa82e10bd60bfc00a81d50a7606d411785490a3619443348928836b14bc29181b483ab0094170812103aa17c40038c3683ab0b8401285eb00062eac30b8b9a839f2224442863b111505161c288f880c713fc283806281f709cc031c493002901760be8824804b009408f811900e2075403985df0bca073a012c0fb004a33e40068bfa80b302c405a8862804b076c07d84ff0a220fb41788025028a01641e3800b194901660cd806300ba01644df405d80ba0e144d883ce80bb046408d88f300ba22fa031c11f0232207c031880683b703ec0ed41d581f613fc28883eb134a07540edc54f199107561708377038613fc28880fb07d6269418182f103f2066c08f811b06d60edc0ed8d09197a302c5ec83c703aa0f920edc3b706060bc40fc811f02360d940ed8beb1766075c1f2c8f3006a207a0edc30305e207e408f811b03b623cc40f83cf806a2efc0098bca876f15345fb80771a110dde17c8303039a047c08d804d070a13fc28880fb07d626940cd83770ab233321bbc3771a12348c2a38c0a86ef0dac03b854d17ed0dae654800b17f503ee08f811906060bc407d836b136903ee17082f906060ddc0e681f501f630e429791211816002c65e437785c207d407d811f02320c0c17891410a6e07e465e800b00e2302a1b5c11f02320fa403940fb81f60c0c17885bd03f2047c08c807117d6003c5f141cf85c20be418190e30a3607342978c3881f714442de82e1060603ec3088c210a66166487140fb85e213fc2de86a303b6144402a83ef060607e40cd82ff023e046408d811d04a6073c43f881f11e6255c52380ab187603ec1c2803513622eda0edc2ff05f20c0c17881da839f0bfc1788253023e04641e6879d1a4e073c52641db83b2076c8914365878a0f345fb4363823a00a42ab8026861729f40c342e185c20c0c17c89b1038d07d627f8507092e07d2170c01706060be40e481c70766167c2d6830b05c22e3a185c50d023e144408e830b0052009c0b9913706c50c2e65082ff023e0c0c08e8029004e05ec1ac801319c90b8600b82f9060607240e383b3000630d200bc3850a22141c18580170e82066c17080891736000c61f42e181120b8464440f997ee002461b40838a22141c33083b680cf057c0ac8c74802f0c2c17c85110a0e0c0c03381cd038e0ee42cf85ad0b5e020c1b28375002a0bfc17c830305e20a3c117823b0ce204dc00b80f902f90d96041811f023202240398b9b00022ffa196c4ff0a0e1252189c01f0fd903e627f82f108fd020e03382f9060607342d681c70b5e0bfc08f811d0052009c096817713a618b2033c08300ce070c07c41f5802a0be4178828e81f303e40448caf00162ffa07cc30b1872047c08c80f907ca01ca07cc11f02320c0c17889b480cf0c2c04181c31872066c1c2811f023217ac033898900e2253404481d3002a09cc67e8cd11736279c357406780ce020c0e1830b187203e419680490a35019e041830b038630e407c80670a760534097913680cf020c18581c3187203e4296806681f30be417883770afa0a3c00a40678a22020c0e18067223211d2033c511061614342f5836509fe0bc488c83f100ce146c29a86a301f20c4c6018b9f1a020f3c19d81f486271444185850d06ca23342fa8a5714b6171458140678a2213fc1f8830b0a1a0d9408f81191a122e9c605833b12aa07d440e8067100507d608f8119105103e628884ff07e20c2c2868365180e2e8c6828d4b06760f3c52b408381060e1417c830303920ea42cf85ad0b4e13a2041c30b03360e14288850706d60edc1dc81b90b3e16b407c808282c713fc08f81190a2201c403981f507d503e689b836b09fe144428d853907d6269407c40fb989630c403b8be281f302246998cd100ee2ffa041c5070a220c2c1b583b9076e169c2d785ad0b3e06e40e1819b070a0bc42b4855d004a03ec1e1808318ea31e407c8be68107066c1b7875721ea1d0c0958083062503ee185850d05fe14440b185ed0a6e19441b1899701f6159c211818904e6005423d86fd21c9108e38f87170e96) (ReplayFast.packedGroup 6 0x1484178432d8666140c1984015881e0052193c6171ad50c0e177825102f90bfe74586171d1904f619a8b2502790be626a840501510bc626d801485d3148415e8b590f5203f423384b509b6063c05442e1862a144a162c57d01f20c54247838080a70d840298b58858715544e942b7856e0ce45fe42b795063ec2157c263010506ee2be81ba853f09bc041425f8542176a089c11309562b84087424d844e157c20940a38a8a0d2204ec09d10ea027c4ff409d8146027443c4039882200e2124c451055e0132115c22b041641240d28e2284573fc470b81a11fb1082e0cf819d1c5d076e0d2838f030b17d40f340ad88ba149c0c280ad03b504f65e8813d139908160af862f14e107f6056838083ef102c27041f583f201e20f6cec502b23b2a0f1c1571af907466d5849d1b51073e218831c837712341c041b58e3e1bd406841af8a0219420b8c223038d05b60b681710105064625f82b322c9063e202835b0631062e35d818882ff092430c832682f33f7c30b8fdc82c715f425b4015802a0eb20a7c0150a0904f600a83fa825f00542734123802a0f4a037c01500dd047e00a81e2814f0054053411d802a0ba208dc015056d046600a829e81f3005450340f7802a288a07ac015037503a600a89ce816b00542fd40b3802a0ec2058c01504bd02be00a871c80d300540344021802a0082056c015040902ae00a9172815300540d74083802a062a033c39b06fd018e00a832f07f60e0a02ec2230825014e07482c504ca308a01cc047141500d625691630a4602f418d85a70c4215aa012c51506560c6200bc52713c9005600a84231a1a185c67e4015802e00d4012852f00720052012c017006a14bc01c851b004a03da01cc039023a005c08f87bb0a1a13fc17f851106060bc429d85330a6e094c0be861100ba018c4c4844d03fe014a02ec017006a14bc17f811d023e1eec29d83030a6605f4117813680a702b404140258a320be4178818f051e08ec012403989fe1434226824b002e00d429782f905e200e429d8bf1002a014c14781910a35014e00b852f051a08ec012822f0271005627f8507002a124c11d80b28073005c01a82ff023a047c3dd830300ba2bc400b4035823a005c08f87bb0a1a13fc17f8303089a00d40bc8053007202ac1f24035806a13fc286844d023a005c08f87bb0232144418185c30a76037c88b8af102a207b41f7858107d644741f8405389fe1434226811d002e047c3dd82ff06060bc41298179015e00e65788067173e2e0c0ab8b88806b13fc286844d023a005c08f87bb07ca0bfc18182f10072014c1298179015215dc31a845b03ee00d4057806700122df2057c3e5023204741a2403586060bfc0bc83e5006a02bc055c0ab016a02c443040af827a019c5c440ab87ca046408e887101562512054c2ff05e2094c00b84ff06061a8c0fc80f5136e020c05680af0152170401a40ad8a1a0bfc32882f109fe1a8c1f280ad1146292455189b30b82150c69f40ad8a1a0bfc32882f109fe1a8c08c80ad12a225b44b585c10c763552056c50d05fe19441f2811d015a0fb40e7886f0a86350a041c3e5023204740418887132903d628883030c1e184402cc53304b100d61f28119023a016401a40a987ca02a465e40af87ca046408e88a3016a02c443640a9849a3552041c3e5023204744ca80b5016221aa02cc3e50232047402c405389fe1434226811d002e047c3dd850706060bc429d8af102a2014c00a84931312082c0fe405389fe1434226811d002e047c3dd853b06062bc417f817f029e00e411586bd002e0bfc27f850d089a2bc432885170a1d00e617c82f1051e02ca01bc3c513dd00ce1d185730b61005e1f28037002e15cc01c89890012003c1618bea802f00cc02980170a22141c04140398066014c00b85110a0e00e4041c123078100e6041842307ca02a40298033002e143408f8511023a00e2041c42319020f9401b80330752020c0a989a10153000c5c9408380a62f2c1f28033070a047c08e8363010633240ce876300060cdc0148b928107047c08c85c301f100de2888507006600dc1dc405380660f9408f81190a22141c0078011000600246508ce5171e2fcc2f589890b860b8409183b8807303fc26740378246020c012403592b202ac4404033815e0f1c0578497015e07d41f2811f0236047407a8bf3025e00940298163178e02a40198037006a00e43f24037823e046c08e8033109600dc3f040f5815e316c0fa83e501ea058c1e7802482c702bc08f811b00a6058c5e340af865a0f9405781b517fe26240088cfc836b02bc0da8989135106d61f280110c2e34320b1c16309d100ce08d811d10a2047c08e887700661fa20b1c11f0232046c0b188bd006620120b1c11f0232046c01c80370fe50256292809481f714d412c40af83ea13fc28381d1025e058c07d80ae82c7047c08d802500a60f94001800f023a33345e68b97195217ac642819d09d202a423d40af823e046c0fa81d1025e009402983e50006003c2888303015e2efc64e8b8906c60e2c23f819d034231d465c85710a5203fc2da81b50c2102be08f811b03ea0744097802500a60464038807302c60f0c057838b07120b7c5ea40af83a60f94001811f02320474057875b171a0dbc3ab8743061e0cdc017814312c602a444141d187ca00245fd83e50012)))) (q (q (q (ReplayFast.packedGroup 6 0x2f441d0882f052f0b04237829387c602a2142cfef0a6a3f4a066c0cd1f0d09b6136828505263fea14ac0490a350a4e29980491fc6015c7fe85730a350a160398ffb04db012430b831104da01cc11d8619200d09b630b831101123f940a3834284d715f435e40bf840602fa024c52b0091097e112843e84b7035c474420384da22aa04ec0091e85012604e825b0092080c12ac0091e8d080e0248203053108761e68377148a454a101c09d0012096a04ec203013a012412f900f014b185c809409d84be012405285170986027413581038c2e410204ec21d0206012428b8515013a3d1c2a0907904aa000c118824f04a2370427180830c2a41ec3458b52813b012404e821b8c32072630b907e813b149410e81030986086c09080490a2e1454142819f04aa185c04e82311e9e2d4c001868b1b92138c0e44285809209fe30b907c813b145c28a8a27045a08c4127825116a60644311868b013a020c27180be84d7419c81f827d201d097e12f804904d3003c7a3425f8092097630b800f1e9d087610e8049014a0d3212dc04907e9095628a82e4849b067c1e34223879a0f1a10ec049014a419a10dc0491dc2012430b8ede840714b402482030427185c7f3420380923f8a0f6c33505260b520f1c3b50ac50746316863308e2332a0e1cdf7033a39a20d7c21704360ca20d4c53b00c3278c1a8806105e20cc2030c061164902862448018813b0274050406387c2018a0a7c52f029d065e1768302825f14bc097401d84d20072019c5270065063e140819681b7148c06d411787d2314a072c2a906f501e61d981c300f2039204cc4150046026208ac21d07a501e6256852f108e02f431385b70b7215bc12640738a66063a00fc07900e6044400f8c9e822718647714111868a32aa087c3ef033a067c6fc40e1833a069473e40d980320f0200fc4110631006634382550a4a18ac13580d9055600641118083051215c429286870ce61a7400f85510a3502ae16b82c90ce5007e30885090ca1006629286870c5615c42d880190c9a007c0558677013e02a41ce8588815708bc12a40a389ba0c0204fc67709ae19ca00fc347003d00be20282f9015608e200fc5710509007610f91548033095411786870ae214942d880d904aa1f5c28d81830c560d040d7826b05460084328845509f214042208271070a0aac0cd82350b0a194c33b8493075200cc06281c7226213641778203005e275c2de85390a6e028c07081e30032074404f80d7075a007c00e810e813f285404f810f10a6215c42a84010992115c42e409f803e04ac1d68b390e15006600c884f0ff2247c48b891b124624644788905022a096c35684030992128c15c825c8033027c354825f00320a543f3409f9132027c57b40198f9a1f3c37485bb0352225c57a80190ef9038608b80e1101e271c4e189c5138212ac08840e181c20cec20086a904be044c3e785bb0352277426489d481c320544088391102d028e01781ed0146038440782b70599028e0f18213013e043c05182b7084a45647c34213862636746cc82b7234507b6017811703da084c33f8459052e242a109c85d04fe248a0f6c7c70f9e1cc42dd81ed0352084c3fc41ed90b607b413fc2b7080d045e46988d10fea235446b88db09920fcc08b842c81c30cec07082a104be1f1c3e787310b7609fc0d4809f10e509fe4dc89ad057209fa19dc9db13c227644f484a502210b363fa87e31026205c04f833a852b027c41b8835107620ac264840a83db2af452d81ed123d028e0518381003a226444a88971122128c088c4c90221043e3f787e10fd61f9c1c887f08147028c45088a910b6227c44e88970d52128c08784c923520ec2051c4030bfe1e8c3d687310e66028c446887d109e07b615c829504fd06be292868704aa18ac13585710b6207b433b8375035d07b615185250d0e18ac12a826b0ca213e416686a30bc216a20f1c1e3076e07b222bc45708591166251867c885b1aa4251842c8773140428483b8835f15c433b867309ae06bc249445184461842216c77f235219f21d8c11708b20ec2142c4f7095e0a12010c2d70041108e25784d301510cee251842d0ef219f206cc0d9054709543438571045e19ca06cc0950ae2149434385b3081e18ac12a82a3095e135c054864d01b2146a151c0950ae2149434385b3081e09ac4f982cd0546020c3048607050a13e419d436d86da1842209c4af09aa44fa205c3f302250e4626483f30d52044a06cc5710a4a1a1c2d980d90b9e0e42203c01f07f705646e181571b650fc611f824301050fbe6f881a11cd506d65b5827b03690fb630c8f3287d7185c79843e5811610fa1ebc03909c2105418c43d38a76053201ac17706c200d20c7c34f031d0176343852b0632025402e85b0879f1a1c58f42d580e60b5403a43c783b22bf45ae9152876f05540af8ed2876310043bf43438c323fa219dc69b0ca20bf430841d182b207441a1833b1fdd05666d48fe502b23f420f1cd8503c635ea1d6cd611ad235940ab83391ac644dc6b3427188f209c4328431387020c4c4154381803a0064449437b8cd61ae21b1c57d06f50d6e1ed834b065d0b162be882f07422f4420382c484ab149412a42398ae208e2033c3d700cd084610880f907b211721a4c5150c610d16203841500e50cce1ec837e831f14841998331031e) (ReplayFast.packedGroup 6 0x4ec2be818501123fb4016c119096e206c1f0815900860bcc016418580fe15f40a38fed00fe15f423281478a6612da08dc07f0016003c727410f9fc209b456740f7801e3642070c57d01c20dfc1c1848f023503861f18293023606ea055c1bb0a2502a60de86bc8123149c16b407583a601d203fc0130afa07fc03f81a5012202a440d83e1057e011c16a40a98122051c0ff409b86ae142429981e30579024603f81ff023204ec2be809b012212dc40d80b10a660e140fa810f01520e740028dc31b8e35940c28dc4815315f425b85330162010c0ac83e11036046410483c1130601d43c480a918ca0c32054c25f0cd617f204dc1ff00fe06942be809110360f840ac809b06ba02a204dc57d0162056440d850906ae0d2c1e0409183fe01fc08c813b015501fe0ff807f023a0464048857d01c203dc15684b71036026c14b83a901120c240028dc6861300146e180ed1b890ab60ff807f028f051c04842a18c2e35ca0a3c0250112002c0078e5081ef07fc299814681c307fc07b816303ea09ac07040f780fe07fc048857d0a2a03dc14dc08902050a5e1f084f9089503860058e7880ff0a540ff80910a6601fc06c811901c20014193819d019a185c6f540e1800a185c6f340d9800a0362058c57d0086123c1f0881b053602c419740d98c2e36f203fc1ff0afa01fc40d83e102b2010c247835f01520d5c19780630536036203fc1ff0a2a046404882970f5201fc1c282a102ae002c07082ad019a0e4a156cdf31cfe061473e42a18a66002c30b8e9c852f07fc299811903ea0a5c0058e791bea0cd4743429780163a12130c3a506660a820dcc57d055a0ea456a898b185206e433583128423003c7a141ff8122185c0078f5c83fb084400c40ab8afa0a3415f910b042e07fc17580ab0d0e0bea0fac089012106f604d81bc8387185c82641bd8a2a20cc1d281fd105d026e28a883317a220bc00d829681230a541a385330a6e04ec2be81bd05e60d9c048881b03860d92048c309027615f40e183e102b2010c016c48f05aa104404d80a901220d5c1978261005a05ec176810b03e9070e0058e7b038603321b3c533082d0bce29b857d051a0afc8858199042e206c0ff82eb05a60bea0dec51505e606f42be80f70a6e0d9c2be881b06f7002c1bcc00f1cad0d9e1d4836720ee015c858436787520d9c021837906f603340cf83819ede000c6ef437b800a36ea1bcc3e108710d9e0058e7b01da3a520dec57d0a2a03dc2998367075206f456a42f38afa03dc1798377801e3d1c1bac0571edd0d9e839805721550d960058e9686bf0f841aec41105a90d2e0318018834b0f742479110830b06940c24199851a0afc885825f03310d1e0078f54837b1a1c04a84df037a174219ac19d01990a562be829480db01b419a4149829207a41a1c3f1046501b6008806c866b02cc19a861707ee0d067d9853b1f250cd60598335001e01b219acf8d0a763eba17cc3b300b909e659f8be5079106660558673013e1a8a059c1990166185c7d980111e2502ce05981990a56018430b8f130006369a0ccc3471f5e02cc785852b00c2000c6d040b3868202ca034c57503d620846148647033201a20b7c1e502dd045e08b827905f21f2a0bfcc190e8e1b7c62340b381660cd47d38f8702fe0d0c7d7834780223c2a1a1caf31f7a095c1a14345879210bc25341db8a560182076c19f019b055c35d90fe816710340bf8347019a0d140598fc502ae14ac59a8af3225e3f2c7e48fa10bea075c0cf83a7060e1c641c2878501da0c62059c617068a03341a383350166004c7d740b395e62cd435e8fbb1f7e3ef40ab81db000a38540598da0868b03341a38335068a09647e48521166a44bc7e58fa1033e43fc38b90f5160e369c17488dd1f660e142a54345868e033430b8521066a00146d082e911ba3ebc1c282591f7a2cd48978fbf068a3e6a1a3c3471f5202247e04347868e185c7c643478c2e11221a2c19f0a950d0e19d8f9a8683185c0448fa88677012489743358ab63ed20f1c46b03c50c06247848d07920d7c1804087810e00a2198c47308de00a2194c0890981021649e8085065d0ace2b9836481e30acc07843118a5610bc5e8406786960c4403343138b720c4c2db432188121172189c51d0b190c4628b831885270f64149410d88de0d9a072c10d01ca0312187c0d703690b9625e91668343068471c819d1ff906860d082e51c310c0e10f8924853715f4033804307c212dc14d806309a620bc28a8b2701350c061ae80a885f7072c50d84c4858b14ac16242ef8e3e1b4486a409b85aa026c64f82ef18ad056640d84af0085043e1fd8159021e057c80842f98abe0bea178c39502a90b960d2819f1c490556254830e821f05540ac40e1821e37cc0708e66858f28f438b4199859e0b1c17782eb0332064a0b3c16502ce020a124c08b04910b5e1d1821106390b36345862c853f087c14f42b98c2a38ea140c1df0502020a15bc1d3030d0aa61c5860113e90a8e0ce818884c311b4211402380460c8212fc2b10b5e286a0a2c2ef04bd012e025804d0336051209ec1a1060d009602483a517a20e8409e837d0f520094418834b07c20f7413080a8827b012407b851906f204f2142c6171e4509b613682a3050a004478f85351e2d0a8e151826d00261192151cf1d04da00447f642a18092)) (q (ReplayFast.packedGroup 6 0x43ac168403783fa007a011c18708a200ca00fc01f004614ec03440238216007c098802503d601bc03681c9004601a428c86d9032a191c14382310336052c0a9816d024e04043858c2921d601442668615006e422a034c1eb0092208450983cb046208b412881450326020c15881b7020205cc0e8402383d6012401185190a6a1b640ca8647050e08c421f814b02da00e41eb8b3f063a023c086402383d601a44108a13079608c41288145032610fc04181b70202008c049827880df007c0f58049018901468509077030a42c200fc10b03f607dc00f810b004a014403680bb00de030c2668225057207c430a8352818701bc085822080df07dc085801f004a014403680bb00ae0bbc7ba90b5067e079429d808b104607b401383e700de0d5c06f81ef018502ee83d906d1dbe121415e8e2703e210ea028c01f021607dc29d822307c202ec2c581ed02d6111c27b84d306fa0f04045843b00ae0e0200fc0cb021607dc00f811700e601240d4853b03ca01b40a881d303e60bcc13d80ef0e3e1bd487581dd0916118421480d101a60f0c1c280d501e6162c088805107e244dc2c1859d038a0744147823283bb07747b042f3867e3dd216cd04500223cea110c6151ee507de08581c908c6042c24181c988be4232085c1c90c32042c02481a901ce185c0018dec803f14ec1f080bb003e162c2348bc081cb0b641b840c58b02131c06284b1087e191c118822f0442020c0a586a504ce040401c8c2901ca18b20e4c61901120722085c619050a185c0088f80820307ac21f81f709c2042c08042efa0b638f411290a485cb185c720402782da009a133c26f04ce052a16bc08b01810af60ce830e850b185c30c909a8457379430a8de2844f3dbc7b68f3b040a36420b7c53502dd081619e820480d715fc1014025857a009416b802500d63f8c15e84810092015c89b85711ff90096012806b844e0af403582d683ab13ec284844d06b501ae15e82270c2e01ac7eb40158a760d3c0ea8af1162a0cb426d801506a9089e11384811e3a0a2c25d422789020a141458617000636c2109c57d0407012489b40258112084a00fc3e100c2009400f410b89f6042a08ac3bb039608ac50f4027804e080c04140678a760454113881880c7122c1ef86b722050186024835100c22c9c033851900c50b5e0358fd485ab0e141244293885e10c407c8293091e443a161c52b06360b0c1a442c78e3e2daa056c09101590af615e86150c2e400a15ed0090c32400203ac3c300f601d215bc61520650ace15c8e3c84fb15fc13e42ad9c4e068471c42a9870a0daa140c28109c90a465798e9a84db0b7c7ba41178522045a112c38b0a7609b204bd0270c2e408a043c351085e021c208809705fa089461186c081d303a426242a78c2e3882051c4b5085e00bc34380f9065e134c051428b809206a20edc53703b50a0687587b2817b14bc030851906a227ac05e84b5014e06cc1de884507b6024c16a413d8bea04f2136c2a90bf2054c38f82b707a501be0378248825304a400c425f800636e212ccdd900063da212bc48b04f6440a0f2c1e5028a0f4a0c2c389085104a60948184844715cc25b41f18a76022c0f6882307860f940e9846083df080c37641e1826e14c409c41df833e088a0a4c1df0291068629d8256830306040d04145843205120d7c2f7035d007e024801e833307a414040e781ce0a9a08bc53b022d061e1d182b28283012488440eb896603aa033c39b00cd00b6090802c80bb15c402e4015869e148400a8b4a823736540008e5a811b17d4474407f95b21082035c02d00d6003c142406b805a003c78e402d801e004c016807f02363d547b68157009244847b8806b1e7603b406680051ede066c0ce8d911c1a022c2b281ba80d70a3488582bf03a607bc0f0819b024e1c14863814104960d0a016c00f0026046c01680890092185c0028f4f020e07c46ca8b2706a206643d4402d802601fc08d802d011a185c75b8f5d00d6012479f80052242365402483510f520e147be81d7068a061c708408d8996022479a8f430c2e09647a680cd01da066c0ce8f4b014202543438af305ca15b40468e2884b3012489042398ae20be2104c4eb094d043e009834680ff01fc0078013021e3d1c0398f54821f3d5402c837480ff003c03f857f0646004c083409b821e3df203fc01300fe185c007809b00e63d7204dc4f101123c1479a8f4d090e075c0028f430a6609647a5819f06160f0c07e8dc880ff00b404d807e833310bc0cc407f802601fc039908080ff01fc836409b8026026a0ccc57f094e066204dc02d013608240398316841300b4044800f1e89026e04d8073001e3d4a04dc08909e20124832853300b20d6404d832c83ff12d42194187833a0bbc0c341f581160a2c06140a38ce2028c33b413f8e1a1afc09f41e3858e061a0dec571012a0f3c1c285f3149506ee2b8868713e602541e78673081e0db20c2c9f3014608e20acc5f3142100ee368803a8237002c1bc800f05b9043e1e28372816300247aa407f8112420402b853304b2427a021c4d5092500b6009811b00fe010c0168fed01623f8a016c11b008601fc087802d01c205640588297000a36a20acc0e106223f82016c13b0afa00b403f8464821f01fc2be853f028e043a021c07f008603840448fed052e00146d6404380fe) (ReplayFast.packedGroup 6 0x1d4010801504aa002414c4015802a00ec05840218046008404e802700123d347a28f49079a093416f8f4a804f00240358f348043009c01c803b211242148408037004100ee0048106807314ac01c9045008a44ba01cc52b007201140e14039a25e070a013c53b2296009c29581a9007200247b88f6d1ec2077c7b740398012185c08d40278a761af4295857f0352009c01c4033800636ea013c0090249008e011811900de00ea011c1610046009c1099068804f09ac29d908f0c2e4212011c02705be1a1c011803a804f00cc013821300770d348334027827609ac162853b0416009c30b8faf2112421c7168ee515fa0f1c06b871f00b600ea013c20b1c62424c84b8ee7004e093457e838507861c7c1b186f50682035c03280ce806715f40288033040640f2019c05104d614ec82686172089008e01983210045014614a8045851a052488540439d36185474c403f800e35b201bc5250ae20f340ec81bd03362bf403b8719070a1e6c0ac8206804f076409e4021a112421c12686251d15007e00480031add007624582bc8037007c00d82df003a007c00d853b02c609f401b80250042415484f9075044a0ab47b781e50006377c045831f1046009c0f684a704920f0c19b83851659008601b801d004a007c00d853b04fa012402b903f1e8e067c513800303ca08b4128824f1b82020c0d68020806f007401b808904fd00de00d801d003e09f404481030112009400d801d006e007c29d81630c2e067c7a780b303ca13945138051090e43ac0018251049e38a41b88dc905aa020a01bc01f003614ec0b1801d0112165a00ec01d0036007c13e828b006e00e66dd80031e7500de00d801d00e60a2c0128381003e006c29d828b033e01240f28151144e07cc127822d0106008634581d0803b006c08b807300ce01240d4801f04fa009429d8163226e02fc05981e502a2074c0f9801d090e00dc010861720c23b7482e8dbd1e7e17d405b815f07e221cc45281430cde08ca01bc6171bd2000c7bd4021890e067c1d3830b0e3e0f0c8758775222e0b4421a807e803b185c12c401b803e006c0f5910a8037007c03a8039003600740108f55003e01242b8851b01f6028400c8687050608bc316827108e2194417e826f0ada071c26884a08043007c02485710a3603ec05080190d0e0a0c117862d04e211c432882fd04de15b40e384d10931007600f801b01f600dc01f80fb0ae2006434380c7058210cc117823f09f206ec339801d0d46008425c403f8ae2006406382c108660cc4117824309d613640dd401b803e01d401c82d9007211f400d908721123d547728faf033e0114840803f20ce0e2402190850bea000c0f381551b9a054c19b822915360452021d08120ce0e240cf853509ca289c3688003049e43546e68e2d02e60b5a01fc0390036421c23e8ee5033e007c02290811eaa42240248053210a17d40018dcd045200fc28c8043068a030c220831d0cf60e141718307046a29b40e98267058500fe0cf8a27007e093c1288e2d05ae050c1f2405380a61282022c039003611f47729087033e3d548448049003e15f411d8535210a17d40018dcd0452010c0708261011614048338513070a079c0fa81530731010e7d78e2d0396010c12d401b807211f400d804500d200447b08f6f1ee23db405d8f4680d314d40088f611ede3dc47a383c500d1011601c847d008a11dc00d8499011a00447b7408d80da0044046409181860822046c0491d623d847b88f6d188230f41e280930da243ac86b8c471c1a0e141a280c30639013e5a98232808b014c24c401b8092007c11d8535003600447b78f711eda089c7a3819f0bea0ce417881551c1a0e14055401b8afa098400d81810396010c2be82610c1600447588f0b1ede3dc47b68e0d01ae0232021c0f1009e03ac33b4039803e114c01c8075008603ec0e180890c2e3ecc83580912106121c050823900ba09cc71883850319010e01c81c308a600e430b801f011201147ae8049089e424c84b8fb31dce41ac847819f0bea000c6e882290136420c24380430836027c1a280c3063a2d142098438818710c4170409f839638c451d80d701d623a2021c049146a2d340e5915b008610e204dc0490afa08ec130801b03960a4c51a8a310602106451d40459eba41ac02983f88073007c024911b0072185c0088f3e80730224229801f007203ec30b8045093600447b48f7d078a028411c805d04e60aa47084045811202b4248403988a6007c01c804500da185c0618011033e3da47be8f7901360f142fa87590eae1d84875879b0f1e1afc27285c70b22062428c8436808b185c0448049003e08ec248857d04c2006c0e580110c16185c7bd8f7d1ef2027c0cf82930bea0c04518841d147500e60248453003e14d411d80b30c2e022424885350186067c5138053009214d411d80c3033e05bc1278251046208b412c8083090e1a2c166803903a60c2c1e280071bd500e60298535029a10fc2b08b3f008a00e415a409b81363da2061c0111ef502ee1c4817e813f3df47bc82051b29024e2fa819f0e161c7c3ca879f024e04ac0c486f70b22171c0ad815d046e09dc1c683870d2609d439a40758a72050201fc4e50da2067c1c78281060e01d401f408f8ae20064343809f01f101be29c8b3480a30e3c02884e480d3154c87584e480a3))) (q (q (ReplayFast.packedGroup 6 0x14bc0254013803a004c00e80210a6e01d4010801d005214dc232404f8c2e39d200ec0210a6e14e400e404b810244ca00ec617003a407a010c0210a6e043a01bc617203d00ae30b9026804314e429b9019003b00440d1400b8c2e40ea002c00b01120dec005808900c60074005800521ce02aa002c01d00f20014016802900da083c037808b091609ec025401d80160224005806300f20074029819d0056088c055401d80f200b4014802100da003c7588f61003a3dd2015c02d0a6614dc21e80cd06d100860298078801701e403180210056016c01b802d001600e201bc049009e0d441048b268057018c03c8021009e016c029852b005600da029c02d00ed00de0ce802d0052186430b806d027e1d8429587a9070a0b44854402180c601e4016803700a60084174843c80a701a4043802d00420d4406e802d00a603b41b44069805a008404382e900fe01a40058e9280d301a40ab81e3010901fe174802d005201840368093012201fc8578eef003a4272049c19d056502460ab802d019a062c13d90b8810f001401681db004101fe71382e91c6d0016002807e810b002c6fb407f805a08aa03cc029004901de04982b280c7018c009834700eb00b4142404b8096035406881b50de6066c3ae80e480c700a4240405b805a086c016849e809f00b430b8619000a37b2015c7a9164e01840434029805600a4026c245009a02b4063404d848a1a1c4948019064a02841448283009a01fc04a829f104901368b1826f025d011e2858063018100a601580290afa01341468047009201d488f88250bee0aba026c02b00520914296813b009a277c02788250272016c044800b196200d403c811d052e0f5202dc02b005201344ef804f06ed0136014804d005609142be90c1027614f407180be809f09142be82c52266458c03b82bb009d013609d802b005201340878089013901362788245058a44cc8b1804d02ea01e2026c52f2266458c0f082f518b900a601580290afe0a34023852d223e442c1678075055e2092023c1b1143100a6014824501c6011c02680050651013612280e300e602fa023c029048a038c01b4029805604ec296824500b6021404f8035104a04e403c80f50512447c0e88191053613d42768c230122013402383150051013602680990631027e02d80d9010b0e5c02dc05b011202c402dc09f04ba09148b181532266066c04f802b0a5a04ec005808500b600d427a807909da03d40488289223e092c1c981d70e1e43fa02dc005001e016a04fc09f01660914296802b027600d44128139001601e4741831f0ca213ca04fc2452266002c8b1852d027600dc01a84f500f213b40488378810b09148b18b69226614b4015813b22422cd42bb80bf006a01e416180f508620a2434e8679223e124c16784d50bdd01e662e830305d62fe2015c02b014e091403c80e30a5a209409c80810c9a02dc05f4079805601e404280890056027c03cc245017214b401a81390362020403c8650810b091401580b902760214059813b048a00ac05c8085043502ce0028dc0810b14b4899916303c209bc04040638dda0212015c02b0a5a09141928825027206fc040826f00f202ec05f802b064a14b412281390102209413781bf00f202ca015c02b00c602f4044800f1ea100ae122802b027644cc8b1821f015a073403b80c385d60bd412983fe817f004c63f40bd8c32018a05dc651016f14cc2b0832c8167038c32840798a0211c4346818280c7018c037c00f1ee9018e0078220806f001407b402b819600ac01b80630112083a031d06d0c3241c201bc02b00c600dc04480371dee01e4192806f07123bc203ccdff071601be122852d02723afc0cd806e80c701e4044807900c60c94058c013068e02ae02b800f1edd018e0318078813f00141154063801e38347ba8f0b04f6018a03cc02b043601e204ec013042101e60158268806b08f4361402b802600ac1229133104a14bc01a8177013a0a1201ac825048a44cc297813b050a01cc04d803500f2020201ac2450a5e00d40f0402b802614bc4128245226600ac03c8081068e026e137807309e900ae12291330a5e026c0158347013b1ea459380c9034d026e41282452266087c09d8c7f00e605f401ac2ed042a00d488f40938c320b9203bd1330606458a01ac28f05ea0a3c1208076805700d40bb80ff06c20efc49d802a811b0ebc0e7407f877207fa03bc2f7054a04ca03ac1ab026a08640c9406f84f6122c47c406983ae0b9a033c061017901962b88206803f004400f403b9faa006e00d8015802a0092011c2c903320a3a00ac0650046395c03280231d3200ec0118065002a004474540158ca6019403380231d1e005429d806b1cf606841488e9480470034032802300ca01a4004810880d30194033801500123d547b0865300d63cec0d0826d1edd019e03280670856019c0328e9900ca019c29d8049047600ea033c00d001201947b980650012019c032810880cf15f402491371ea90196044801480b7185c6ca4053a166185485a4051851a028200ac051002a00341fe4051802a00341e8403782263b7a00ac01505fe005401b40458072010a01dc6151d3500e630b86191d4500de1fa80371cae0a2c0018d70806f0b7414580030541009e004829c8043086c24f4015802a0082011c0091ee5008600480e6802b) (ReplayFast.packedGroup 5 0x661228038802f001400d8075004d001600b800d000a00dc006800500220faa00bc00d01120014052801d00e6003400280490c2e186400b903b011a01a4094801900ba0d44197842f005d0076006800507d6007c024803d0066007201ec0050012013a00fc00d000a0fac024801d003e0d445938209007d007e0068089000a029200ec00504be185c006c03d003e001400e902d1e56012401f8003002236d480c830500ae003480783e707b603e4593403d803a001400f8f2b006b000c6da902d1e56012401f80112032015c807803380c21ea40ea8be5164d007600f8005003a3e347688f2b009200d401d803d1b6a013470e80d7033a00cc139827b206601041c280a1012a019405680c7055605c2020c04900a63e3476880d7007601dc02086cd0e0e04ac11a80a100b2031a019c03b1c3a0674151803314850136002801f206200f46da8f2b007e004480c8305001a1854819801915e60cac104403d80063caa01ad0310c2a01e2019c385009200fc00890190f52403c1c580970ae6206a00fc01b023e09144128aed004e065c00d824515da007c5f884990885009e00d882502ca01241228139048e047c091805b010602d415d81d107fd007e0f9802700290076002900b00363cec1228aed0065001600e8005005205e200ec00500c50036100844b21e604140d781f880030154006801f0002363200bc01d002d004e009853d0d7900c60018db50022406401f8031201e3b4406b852d048a015c09c902d0336029c0268041201640cc36882c680633b4406b80310a5e01840338b270f5200d404b81d52016308c25a87bb077a01ec01e86cf0de6095c03cc04d206501de79584fd1da2035c03b803b00d60ba429980fd201e0f0c01f83e1012e0dbc3ab851f0d96435420f819d205a33ec805407781b601ae0089018808f40c403785811036051c03583852056066c1cf80471b6901be30a903300a201ba023c04700df015c8164047824215d430a9033008e0142035c2bf056d01a600c857100ba44a40374063805a032a022c26504c6134201fc009001e013a00ac015007d00e608f852d048e13d4010862d2272053a00ac045007201ac00a811f0a5a091489c8123104a04e403482bb03a2447a01fc0150a5a0914031803e80eb0b6c021c251223d00e603a8043007201d6026801480df0eac051401380262cd2027c04f1ce101a6144828302cd00fe00f803f1ca5018e0b4813680b714a409b81390382059a02cc05d0756023a029c0132211012e02480130a35011e15f910b042e012c14a828d0372069402c80530ce616bc40d87fd02f6011a029c73f0d45012e009833a8043)) (q (ReplayFast.packedGroup 4 0x40028003001a0fb2001c001000a3cac0148f1c8003003c00480010b02002c00280030152001a005c00500060024005902d015a001e8078003000e00ec0008005007e004402390188017000c00285850069001e00080090b02001c00180050092029c0d9902d1c3a00c41c28395015e403a004c005001e000c0008049001640c4037900f09fa0d445938009009e0824019861520660a34169400b800a003c001806a800f000c00284491f19000e0028089001e005400580031f16001c0364003801600540078089000a000c052800780020a3415f8005015a0b1406182fa8007000c00780050016022400080a5067615fc009853f0c2e00442134003801e001401584870016001c00080512216074c146857f002a009419186171daa40e481b903509de0874153804f000601f40748db9008a26f2005c619001e001400540158c32000400280a7001a0914412800f01124054010809b00224082006c82500020cec885828d00be447a003c0010af6012a002c00100361114123818f01060a1c12881e9041a08cc0968192800300140138007000a44e40004007800a091400d4001800e001400d82470092009c1228825002e0064175804315da04e4192802305960f5c03880010029001e002801b001a0224122801715da0ca400180071e85) (ReplayFast.packedGroup 0 0xc002802d0002039a002c001000a068a001c0250052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30658 : (runProg 6 (evenMask 217) (s30658,get4 s30658 0) p30658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h73 h89 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s30658 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4773,(R (R Z7550 u105 105) u123 123),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1200,Z5448,Z1200,Z1200⟩,⟨(R u48 Z2048 48),(R Z6144 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2865,(R (R Z6917 u75 75) u77 77),Z2865,Z2865⟩⟩,⟨⟨Z366,Z4973,(R Z7769 u105 105),Z366⟩,⟨(R u89 Z1497 89),Z5585,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2305,Z6366,Z2305,Z2305⟩,⟨(R Z3181 u58 58),(R Z7116 u123 123),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z743,Z5133,Z743,Z743⟩,⟨(R u96 Z1654 96),Z5784,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2477 112),Z6578,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,(R (R Z7294 u75 75) u77 77),Z3465,Z3465⟩⟩,⟨⟨Z1042,Z5267,Z1042,Z1042⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5972 u77 77),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2726 113),(R Z6756 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3759,(R (R Z7397 u75 75) u123 123),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z185,Z4820,Z7604,Z185⟩,⟨(R u96 Z1241 96),Z5478,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6212 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u122 Z2988 122),(R Z6969 u123 123),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z475,Z5043,(R Z7799 u105 105),Z475⟩,⟨(R u32 Z1535 32),Z5694,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),Z6410,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3261,(R Z7168 u123 123),Z3261,Z3261⟩⟩,⟨⟨Z883,Z5154,Z883,Z883⟩,⟨(R u3 Z1772 3),Z5814,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u113 Z2551 113),Z6612,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3525,(R Z7315 u75 75),Z3525,Z3525⟩⟩,⟨⟨Z1105,Z5307,Z1105,Z1105⟩,⟨Z1955,Z6008,Z1955,Z1955⟩,⟨Z2773,(R (R Z6786 u77 77) u105 105),Z2773,Z2773⟩,⟨Z3825,(R (R Z7432 u77 77) u123 123),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4900,(R Z7650 u123 123),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1338 89),Z5504,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2204,(R (R Z6267 u75 75) u105 105),Z2204,Z2204⟩,⟨(R u57 Z3011 57),(R Z7036 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5066,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1580 32),Z5720,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z6444 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R (R (R Z7200 u74 74) u77 77) u123 123),Z3331,Z3331⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5196,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1832,Z5837,Z1832,Z1832⟩,⟨Z2645,Z6660,Z2645,Z2645⟩,⟨Z3620,(R Z7342 u75 75),Z3620,Z3620⟩⟩,⟨⟨Z1139,Z5374,Z1139,Z1139⟩,⟨Z1976,Z6052,Z1976,Z1976⟩,⟨Z2796,(R Z6841 u105 105),Z2796,Z2796⟩,⟨Z3864,(R (R (R Z7472 u77 77) u105 105) u123 123),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z310,Z4921,(R Z7683 u123 123),Z310⟩,⟨(R u96 Z1440 96),Z5557,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R Z6320 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3117 57),(R (R Z7075 u77 77) u105 105),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z694,Z5091,Z694,Z694⟩,⟨(R u32 Z1632 32),Z5746,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2435 112),(R Z6488 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3417,(R (R Z7255 u74 74) u123 123),Z3417,Z3417⟩⟩,⟨⟨Z1014,Z5242,Z1014,Z1014⟩,⟨Z1860,Z5864,Z1860,Z1860⟩,⟨Z2674,Z6717,Z2674,Z2674⟩,⟨Z3670,(R (R Z7370 u75 75) u105 105),Z3670,Z3670⟩⟩,⟨⟨Z1177,Z5406,Z1177,Z1177⟩,⟨Z2016,Z6100,Z2016,Z2016⟩,⟨Z2830,(R Z6865 u105 105),Z2830,Z2830⟩,⟨Z4733,Z7522,Z4733,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4778,(R Z7566 u123 123),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1209 32),Z5459,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),Z6152,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2879,(R Z6922 u75 75),Z2879,Z2879⟩⟩,⟨⟨Z379,Z4999,(R Z7778 u105 105),Z379⟩,⟨(R u89 Z1505 89),Z5648,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2314,(R Z6374 u105 105),Z2314,Z2314⟩,⟨(R u122 Z3190 122),(R Z7135 u123 123),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5140,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1658 96),Z5788,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),Z6586,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3493,(R (R Z7299 u75 75) u77 77),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5284,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1930,Z5978,Z1930,Z1930⟩,⟨Z2749,(R Z6765 u75 75),Z2749,Z2749⟩,⟨Z3763,(R (R Z7409 u77 77) u123 123),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4860,Z7611,(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z5483,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2154,(R (R Z6236 u75 75) u77 77),Z2154,Z2154⟩,⟨(R u122 Z2992 122),(R Z6999 u123 123),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u3 Z517 3),Z5052,(R Z7817 u123 123),(R u3 Z517 3)⟩,⟨(R u96 Z1549 96),Z5698,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),Z6418,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7175 u74 74) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5164,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z5824,Z1796,Z1796⟩,⟨(R u113 Z2555 113),(R Z6624 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3534,(R Z7324 u75 75),Z3534,Z3534⟩⟩,⟨⟨Z1121,Z5323,Z1121,Z1121⟩,⟨Z1960,Z6016,Z1960,Z1960⟩,⟨Z2777,Z6796,Z2777,Z2777⟩,⟨Z3829,(R (R Z7451 u77 77) u123 123),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z293,Z4904,Z7655,Z293⟩,⟨(R u122 Z1351 122),Z5526,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6276 u75 75),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨(R Z3075 u58 58),(R (R Z7051 u74 74) u123 123),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z622,Z5070,Z622,Z622⟩,⟨(R u96 Z1600 96),Z5727,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),Z6458,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,(R (R Z7208 u74 74) u105 105),Z3339,Z3339⟩⟩,⟨⟨Z980,Z5211,Z980,Z980⟩,⟨Z1844,Z5849,Z1844,Z1844⟩,⟨(R (R Z2649 u50 50) u51 51),Z6672,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3637,(R Z7356 u75 75),Z3637,Z3637⟩⟩,⟨⟨Z1143,Z5381,Z1143,Z1143⟩,⟨Z1991,Z6064,Z1991,Z1991⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6846 u123 123),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3874,(R (R Z7481 u77 77) u123 123),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z334,Z4932,Z7735,Z334⟩,⟨(R u96 Z1450 96),Z5563,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R Z6332 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3140,(R Z7088 u105 105),Z3140,Z3140⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5098,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1642 32),Z5758,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),Z6538,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3434,(R Z7264 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z1018,Z5254,Z1018,Z1018⟩,⟨Z1870,Z5870,Z1870,Z1870⟩,⟨Z2678,Z6725,Z2678,Z2678⟩,⟨Z3679,(R (R Z7375 u75 75) u123 123),Z3679,Z3679⟩⟩,⟨⟨Z1185,Z5413,Z1185,Z1185⟩,⟨Z2022,Z6116,Z2022,Z2022⟩,⟨Z2834,(R Z6876 u123 123),Z2834,Z2834⟩,⟨Z4742,Z7530,Z4742,Z4742⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4791,Z7591,(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1218 32),Z5469,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),(R Z6164 u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,(R (R Z6930 u75 75) u123 123),Z2891,Z2891⟩⟩,⟨⟨Z385,Z5013,Z7786,Z385⟩,⟨(R u32 Z1520 32),Z5661,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2342 u105 105),Z6384,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3222,(R Z7150 u123 123),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5145,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5805,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z6597,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3509,(R (R Z7303 u75 75) u77 77),Z3509,Z3509⟩⟩,⟨⟨Z1083,Z5294,Z1083,Z1083⟩,⟨Z1936,Z5992,Z1936,Z1936⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6772 u75 75) u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3811,(R Z7419 u77 77),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z247,Z4874,(R (R Z7616 u105 105) u123 123),Z247⟩,⟨(R u89 (R u73 Z1292 73) 89),Z5490,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u122 Z2179 122),(R Z6246 u75 75),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7007 u123 123),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z522,Z5058,(R Z7823 u105 105),Z522⟩,⟨(R u96 Z1560 96),Z5703,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),(R Z6424 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7181 u74 74) u75 75) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z927,Z5178,Z927,Z927⟩,⟨(R (R Z1814 u67 67) u97 97),Z5828,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2602 113),(R Z6636 u105 105),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3589,(R (R Z7330 u75 75) u123 123),Z3589,Z3589⟩⟩,⟨⟨Z1126,Z5336,Z1126,Z1126⟩,⟨Z1968,Z6028,Z1968,Z1968⟩,⟨Z2781,(R Z6804 u123 123),Z2781,Z2781⟩,⟨Z3837,(R Z7455 u77 77),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4912,(R Z7665 u123 123),(R (R Z298 u66 66) u69 69)⟩,⟨(R u89 Z1397 89),Z5538,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2240 u75 75) u123 123),(R Z6290 u75 75),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨(R Z3103 u123 123),(R Z7058 u75 75),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5078,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z5733,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R Z6466 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3378,(R (R Z7220 u74 74) u105 105),Z3378,Z3378⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5223,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1848,Z5855,Z1848,Z1848⟩,⟨Z2659,Z6686,Z2659,Z2659⟩,⟨Z3656,(R Z7361 u75 75),Z3656,Z3656⟩⟩,⟨⟨Z1147,Z5389,Z1147,Z1147⟩,⟨Z1997,(R Z6076 u105 105),Z1997,Z1997⟩,⟨Z2819,(R Z6854 u123 123),Z2819,Z2819⟩,⟨Z3878,Z7491,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4946,Z7747,(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),Z5573,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),(R Z6346 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3152 u121 121),(R Z7100 u105 105),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z723 u74 74),Z5105,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1646 96),Z5765,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2467 48),Z6556,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3445,(R (R Z7273 u74 74) u105 105),Z3445,Z3445⟩⟩,⟨⟨Z1023,Z5259,Z1023,Z1023⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5883,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),(R Z6741 u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3701,(R (R Z7379 u75 75) u105 105),Z3701,Z3701⟩⟩,⟨⟨Z1190,Z5417,Z1190,Z1190⟩,⟨Z2028,Z6124,Z2028,Z2028⟩,⟨Z2838,Z6887,Z2838,Z2838⟩,⟨Z4749,Z7534,Z4749,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4804,(R Z7598 u105 105),Z158⟩,⟨(R u96 Z1232 96),Z5473,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,(R Z6184 u74 74),Z2084,Z2084⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z6952 u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z404,Z5019,Z7793,Z404⟩,⟨(R u32 Z1531 32),Z5681,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2348,Z6398,Z2348,Z2348⟩,⟨Z3235,(R (R Z7156 u105 105) u123 123),Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5150,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5810,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2511 113),(R Z6602 u105 105),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3519,(R Z7310 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5303,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1950,Z6000,Z1950,Z1950⟩,⟨Z2764,(R Z6779 u77 77),Z2764,Z2764⟩,⟨Z3818,(R Z7426 u77 77),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z267,Z4885,(R Z7628 u123 123),Z267⟩,⟨(R (R Z1330 u25 25) u58 58),Z5498,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2193,(R Z6260 u75 75),Z2193,Z2193⟩,⟨(R u57 Z3003 57),(R Z7017 u105 105),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z588,Z5062,(R Z7829 u105 105),Z588⟩,⟨(R u32 Z1574 32),Z5708,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),Z6430,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3320,(R (R Z7187 u74 74) u75 75),Z3320,Z3320⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5186,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1821,Z5832,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R Z6650 u105 105),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3616,(R Z7335 u75 75),Z3616,Z3616⟩⟩,⟨⟨Z1131,Z5366,Z1131,Z1131⟩,⟨Z1972,(R Z6040 u75 75),Z1972,Z1972⟩,⟨Z2785,(R Z6816 u123 123),Z2785,Z2785⟩,⟨Z3860,(R Z7467 u77 77),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4916,(R (R Z7671 u105 105) u123 123),(R u3 Z306 3)⟩,⟨(R u32 Z1426 32),Z5545,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),(R Z6304 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3109,(R Z7062 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z677,Z5083,Z677,Z677⟩,⟨(R u96 Z1608 96),Z5742,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),Z6474,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,(R Z7229 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z999,Z5229,Z999,Z999⟩,⟨Z1854,Z5859,Z1854,Z1854⟩,⟨Z2670,Z6698,Z2670,Z2670⟩,⟨Z3663,(R Z7365 u75 75),Z3663,Z3663⟩⟩,⟨⟨Z1164,Z5395,Z1164,Z1164⟩,⟨Z2007,Z6086,Z2007,Z2007⟩,⟨Z2823,(R Z6861 u123 123),Z2823,Z2823⟩,⟨Z3882,Z7503,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4959,(R (R Z7752 u105 105) u123 123),(R (R Z352 u67 67) u69 69)⟩,⟨Z1482,Z5579,Z1482,Z1482⟩,⟨(R u112 Z2287 112),Z6354,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3157 u121 121),Z7108,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z737,Z5114,Z737,Z737⟩,⟨(R u96 Z1650 96),Z5775,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2473 112),Z6570,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3452,(R (R Z7281 u74 74) u123 123),Z3452,Z3452⟩⟩,⟨⟨Z1036,Z5263,Z1036,Z1036⟩,⟨Z1911,(R Z5946 u123 123),Z1911,Z1911⟩,⟨(R u113 Z2719 113),(R (R Z6749 u74 74) u77 77),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3710,(R (R Z7386 u75 75) u123 123),Z3710,Z3710⟩⟩,⟨⟨Z1196,Z5427,Z1196,Z1196⟩,⟨(R u48 Z2041 48),Z6136,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2852,Z6896,Z2852,Z2852⟩,⟨Z4758,(R Z7544 u123 123),Z4758,Z4758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4774,(R Z7551 u105 105),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1201,Z5453,Z1201,Z1201⟩,⟨(R u48 Z2050 48),Z6146,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2866,(R Z6918 u75 75),Z2866,Z2866⟩⟩,⟨⟨Z374,Z4993,(R Z7774 u123 123),Z374⟩,⟨(R u89 Z1499 89),Z5586,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2310,Z6368,Z2310,Z2310⟩,⟨Z3182,(R Z7130 u105 105),Z3182,Z3182⟩⟩,⟨⟨Z749,Z5137,Z749,Z749⟩,⟨(R u96 Z1655 96),Z5785,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2478 112),Z6580,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3488,(R (R Z7295 u75 75) u77 77),Z3488,Z3488⟩⟩,⟨⟨Z1044,Z5269,Z1044,Z1044⟩,⟨(R (R Z1923 u69 69) u97 97),Z5974,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2731,(R (R Z6757 u74 74) u105 105),Z2731,Z2731⟩,⟨Z3760,(R Z7399 u77 77),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z186,Z4822,(R Z7605 u105 105),Z186⟩,⟨(R u96 Z1242 96),Z5479,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,(R Z6216 u74 74),Z2136,Z2136⟩,⟨(R u122 Z2989 122),Z6973,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z478,Z5046,(R (R Z7801 u105 105) u123 123),Z478⟩,⟨(R u96 Z1546 96),Z5695,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),Z6412,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3262 u123 123),(R Z7172 u123 123),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z894,Z5155,Z894,Z894⟩,⟨(R u3 Z1774 3),Z5815,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2552 113),Z6614,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,(R (R Z7318 u75 75) u123 123),Z3528,Z3528⟩⟩,⟨⟨Z1112,Z5309,Z1112,Z1112⟩,⟨Z1956,Z6010,Z1956,Z1956⟩,⟨Z2774,(R Z6787 u77 77),Z2774,Z2774⟩,⟨Z3826,(R Z7433 u77 77),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z287,Z4901,Z7652,Z287⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5505,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2205,(R (R Z6268 u75 75) u105 105),Z2205,Z2205⟩,⟨Z3018,(R (R Z7037 u74 74) u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z616 u75 75),Z5067,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1581 32),Z5723,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),Z6446,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R (R Z7201 u74 74) u77 77),Z3333,Z3333⟩⟩,⟨⟨Z967,Z5197,Z967,Z967⟩,⟨Z1834,Z5839,Z1834,Z1834⟩,⟨Z2646,(R Z6666 u123 123),Z2646,Z2646⟩,⟨Z3632,(R Z7353 u75 75),Z3632,Z3632⟩⟩,⟨⟨Z1140,Z5376,Z1140,Z1140⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨Z2797,Z6842,Z2797,Z2797⟩,⟨Z3866,(R (R Z7473 u77 77) u105 105),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4923,(R Z7687 u123 123),(R u3 Z317 3)⟩,⟨(R u96 Z1444 96),Z5560,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R (R Z6322 u77 77) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u57 Z3118 57),(R (R Z7080 u77 77) u123 123),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z695,Z5093,Z695,Z695⟩,⟨(R u32 Z1633 32),Z5748,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),Z6492,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3420,(R Z7256 u74 74),Z3420,Z3420⟩⟩,⟨⟨Z1015,Z5249,Z1015,Z1015⟩,⟨Z1865,Z5866,Z1865,Z1865⟩,⟨Z2675,Z6718,Z2675,Z2675⟩,⟨Z3672,(R Z7371 u75 75),Z3672,Z3672⟩⟩,⟨⟨Z1178,Z5407,Z1178,Z1178⟩,⟨Z2018,(R Z6106 u75 75),Z2018,Z2018⟩,⟨Z2831,(R (R Z6867 u105 105) u123 123),Z2831,Z2831⟩,⟨Z4735,(R Z7524 u105 105),Z4735,Z4735⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4779,(R Z7571 u105 105),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1210 32),Z5462,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),Z6154,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2887,(R Z6924 u75 75),Z2887,Z2887⟩⟩,⟨⟨Z380,Z5001,(R (R Z7780 u105 105) u123 123),Z380⟩,⟨Z1507,Z5649,Z1507,Z1507⟩,⟨Z2315,(R Z6376 u105 105),Z2315,Z2315⟩,⟨(R u122 Z3191 122),(R Z7138 u105 105),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5141,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1712,Z5792,Z1712,Z1712⟩,⟨(R u112 Z2482 112),Z6588,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3495,(R (R (R Z7300 u75 75) u77 77) u105 105),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5286,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1931,Z5980,Z1931,Z1931⟩,⟨Z2750,(R Z6769 u75 75),Z2750,Z2750⟩,⟨Z3764,(R Z7413 u77 77),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4861,(R Z7612 u105 105),(R (R Z190 u66 66) u67 67)⟩,⟨(R u89 Z1281 89),Z5484,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2159 u58 58),(R Z6238 u75 75),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7001,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z518,Z5053,(R Z7818 u105 105),Z518⟩,⟨(R u96 Z1556 96),Z5699,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z6420,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7176 u74 74) u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5167,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z5825,Z1797,Z1797⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6628,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3536,(R (R Z7325 u75 75) u105 105),Z3536,Z3536⟩⟩,⟨⟨Z1122,Z5332,Z1122,Z1122⟩,⟨Z1962,(R Z6022 u123 123),Z1962,Z1962⟩,⟨Z2778,Z6797,Z2778,Z2778⟩,⟨Z3830,(R Z7452 u77 77),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4906,Z7656,(R (R Z294 u66 66) u69 69)⟩,⟨Z1360,Z5529,Z1360,Z1360⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6278 u75 75),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R Z3078 u58 58),(R Z7052 u74 74),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z628,Z5071,Z628,Z628⟩,⟨(R u96 Z1601 96),Z5728,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),Z6460,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3372,(R Z7209 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5213,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1845,Z5852,Z1845,Z1845⟩,⟨(R (R Z2650 u50 50) u51 51),Z6674,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3639,(R Z7357 u75 75),Z3639,Z3639⟩⟩,⟨⟨Z1144,Z5386,Z1144,Z1144⟩,⟨Z1992,Z6066,Z1992,Z1992⟩,⟨(R (R Z2810 u51 51) u53 53),Z6848,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3875,(R (R Z7484 u77 77) u123 123),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z335,Z4933,(R Z7739 u123 123),Z335⟩,⟨(R u96 Z1452 96),Z5564,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z6336 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,Z7090,Z3141,Z3141⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5100,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1643 96),Z5759,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z6540,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3436,(R (R Z7265 u74 74) u105 105),Z3436,Z3436⟩⟩,⟨⟨Z1019,Z5255,Z1019,Z1019⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨Z2679,(R Z6729 u123 123),Z2679,Z2679⟩,⟨Z3680,(R Z7376 u75 75),Z3680,Z3680⟩⟩,⟨⟨Z1186,Z5414,Z1186,Z1186⟩,⟨Z2024,Z6118,Z2024,Z2024⟩,⟨Z2835,(R Z6879 u123 123),Z2835,Z2835⟩,⟨Z4743,Z7531,Z4743,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4792,(R Z7595 u123 123),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1219 32),Z5470,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z6166,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2892,(R Z6934 u77 77),Z2892,Z2892⟩⟩,⟨⟨Z386,Z5014,(R Z7789 u123 123),Z386⟩,⟨(R u32 Z1521 32),Z5670,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2343 u77 77) u105 105),Z6386,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3228,(R Z7152 u105 105),Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5146,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5806,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z6598,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3510,(R (R (R Z7305 u75 75) u77 77) u123 123),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5298,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1941,Z5994,Z1941,Z1941⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6774 u75 75),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3813,(R (R Z7421 u77 77) u123 123),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z261,Z4875,(R Z7617 u105 105),Z261⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5494,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6247 u75 75),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7009 u105 105),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R u3 Z529 3),Z5059,(R (R Z7825 u105 105) u123 123),(R u3 Z529 3)⟩,⟨(R u96 Z1561 96),Z5704,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),Z6425,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7182 u74 74) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5183,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5829,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2604 113),(R Z6638 u105 105),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,(R Z7331 u75 75),Z3613,Z3613⟩⟩,⟨⟨Z1127,Z5357,Z1127,Z1127⟩,⟨Z1969,Z6030,Z1969,Z1969⟩,⟨Z2782,Z6808,Z2782,Z2782⟩,⟨Z3854,(R (R Z7459 u77 77) u123 123),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4913,(R Z7667 u105 105),(R Z299 u66 66)⟩,⟨(R (R Z1411 u75 75) u123 123),Z5540,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R (R (R Z2241 u75 75) u105 105) u123 123),(R Z6292 u75 75),(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123)⟩,⟨Z3105,(R Z7059 u75 75),Z3105,Z3105⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5080,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z5734,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R Z6468 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3380,(R Z7221 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z989,Z5224,Z989,Z989⟩,⟨Z1851,Z5856,Z1851,Z1851⟩,⟨Z2660,Z6688,Z2660,Z2660⟩,⟨Z3658,(R Z7362 u75 75),Z3658,Z3658⟩⟩,⟨⟨Z1148,Z5391,Z1148,Z1148⟩,⟨Z1999,Z6080,Z1999,Z1999⟩,⟨Z2820,Z6855,Z2820,Z2820⟩,⟨Z3879,Z7492,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4948,(R Z7748 u105 105),(R (R Z348 u67 67) u69 69)⟩,⟨Z1466,Z5574,Z1466,Z1466⟩,⟨(R u112 Z2281 112),(R Z6348 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3153 u121 121),Z7102,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z724,Z5107,Z724,Z724⟩,⟨(R u96 Z1647 96),Z5767,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2468 48),(R Z6564 u123 123),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3446,(R (R Z7274 u74 74) u105 105),Z3446,Z3446⟩⟩,⟨⟨Z1025,Z5260,Z1025,Z1025⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5887 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R Z6746 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3703,(R (R (R Z7381 u75 75) u105 105) u123 123),Z3703,Z3703⟩⟩,⟨⟨Z1191,Z5422,Z1191,Z1191⟩,⟨(R u48 Z2035 48),Z6130,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,Z6889,Z2840,Z2840⟩,⟨Z4751,Z7535,Z4751,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4812,Z7599,Z159⟩,⟨(R u96 Z1235 96),Z5475,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u57 Z2086 57),(R Z6200 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u57 (R Z2916 u25 25) 57) u58 58),Z6962,(R (R u57 (R Z2916 u25 25) 57) u58 58),(R (R u57 (R Z2916 u25 25) 57) u58 58)⟩⟩,⟨⟨Z405,Z5028,(R Z7796 u123 123),Z405⟩,⟨(R u32 Z1532 32),Z5684,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),Z6400,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3251,(R Z7157 u105 105),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5151,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5811,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z6604 u105 105),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3521,(R Z7312 u75 75),Z3521,Z3521⟩⟩,⟨⟨Z1095,Z5304,Z1095,Z1095⟩,⟨Z1951,(R Z6002 u105 105),Z1951,Z1951⟩,⟨Z2768,(R Z6781 u77 77),Z2768,Z2768⟩,⟨Z3820,(R (R Z7427 u77 77) u105 105),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4887,(R Z7632 u123 123),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1333 u58 58),Z5499,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2200,(R Z6262 u75 75),Z2200,Z2200⟩,⟨Z3005,(R (R Z7020 u105 105) u123 123),Z3005,Z3005⟩⟩,⟨⟨Z590,Z5063,(R Z7848 u123 123),Z590⟩,⟨(R u32 Z1575 32),Z5712,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),Z6432,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3322,(R (R Z7189 u74 74) u77 77),Z3322,Z3322⟩⟩,⟨⟨Z936,Z5189,Z936,Z936⟩,⟨Z1822,Z5833,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z6652 u105 105),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3617,(R (R Z7336 u75 75) u105 105),Z3617,Z3617⟩⟩,⟨⟨Z1133,Z5368,Z1133,Z1133⟩,⟨Z1973,(R Z6044 u77 77),Z1973,Z1973⟩,⟨Z2786,(R Z6822 u105 105),Z2786,Z2786⟩,⟨Z3861,(R (R Z7468 u77 77) u105 105),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4917,(R Z7672 u105 105),(R u3 Z307 3)⟩,⟨(R u32 Z1430 32),Z5547,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R Z6310 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z3111 57),(R (R Z7066 u75 75) u123 123),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z678,Z5086,Z678,Z678⟩,⟨(R u32 Z1627 32),Z5743,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),Z6476,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3397,(R (R Z7231 u74 74) u105 105),Z3397,Z3397⟩⟩,⟨⟨Z1002,Z5230,Z1002,Z1002⟩,⟨Z1856,Z5860,Z1856,Z1856⟩,⟨Z2671,Z6700,Z2671,Z2671⟩,⟨Z3665,(R Z7366 u75 75),Z3665,Z3665⟩⟩,⟨⟨Z1167,Z5401,Z1167,Z1167⟩,⟨Z2010,Z6088,Z2010,Z2010⟩,⟨Z2827,Z6862,Z2827,Z2827⟩,⟨Z3883,Z7504,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z353,Z4965,(R Z7753 u105 105),Z353⟩,⟨Z1486,Z5580,Z1486,Z1486⟩,⟨Z2295,Z6356,Z2295,Z2295⟩,⟨Z3158,(R Z7111 u105 105),Z3158,Z3158⟩⟩,⟨⟨Z738,Z5116,Z738,Z738⟩,⟨(R u96 Z1651 96),Z5776,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2474 112),Z6572,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,(R (R Z7285 u74 74) u123 123),Z3455,Z3455⟩⟩,⟨⟨Z1037,Z5264,Z1037,Z1037⟩,⟨(R Z1918 u97 97),Z5951,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2720 113),(R Z6750 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3715,(R (R Z7390 u75 75) u123 123),Z3715,Z3715⟩⟩,⟨⟨Z1197,Z5429,Z1197,Z1197⟩,⟨(R u48 Z2044 48),Z6138,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2853,(R Z6899 u123 123),Z2853,Z2853⟩,⟨Z4763,(R Z7546 u105 105),Z4763,Z4763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4775,(R Z7555 u123 123),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1203 32),Z5454,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),Z6148,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2867,(R Z6919 u75 75),Z2867,Z2867⟩⟩,⟨⟨Z377,Z4996,(R Z7776 u105 105),Z377⟩,⟨Z1501,Z5603,Z1501,Z1501⟩,⟨Z2312,Z6370,Z2312,Z2312⟩,⟨(R Z3184 u58 58),Z7131,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z770,Z5138,Z770,Z770⟩,⟨(R u96 Z1656 96),Z5786,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2479 112),Z6582,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3489,(R (R Z7297 u75 75) u77 77),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5272,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1924,Z5976,Z1924,Z1924⟩,⟨Z2734,(R Z6758 u74 74),Z2734,Z2734⟩,⟨Z3761,(R Z7402 u77 77),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z187,Z4848,Z7608,Z187⟩,⟨(R u96 Z1244 96),Z5480,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2145,(R (R Z6228 u74 74) u123 123),Z2145,Z2145⟩,⟨(R u122 Z2990 122),(R Z6975 u105 105),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5047,(R Z7802 u105 105),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),Z5696,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),Z6414,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,(R (R (R Z7173 u74 74) u75 75) u77 77),Z3264,Z3264⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5156,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u3 Z1783 3),Z5816,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6616,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3531,(R Z7319 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z1114,Z5318,Z1114,Z1114⟩,⟨Z1957,Z6012,Z1957,Z1957⟩,⟨Z2775,(R Z6789 u77 77),Z2775,Z2775⟩,⟨Z3827,(R Z7445 u77 77),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z288,Z4902,(R Z7653 u105 105),Z288⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5508,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2208,(R Z6270 u75 75),Z2208,Z2208⟩,⟨Z3052,(R (R Z7038 u74 74) u77 77),Z3052,Z3052⟩⟩,⟨⟨(R Z617 u74 74),Z5068,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1582 32),Z5724,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),Z6448,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R Z7202 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z969,Z5202,Z969,Z969⟩,⟨Z1839,Z5843,Z1839,Z1839⟩,⟨Z2647,(R Z6668 u123 123),Z2647,Z2647⟩,⟨Z3633,(R Z7354 u75 75),Z3633,Z3633⟩⟩,⟨⟨Z1141,Z5378,Z1141,Z1141⟩,⟨Z1989,Z6056,Z1989,Z1989⟩,⟨Z2807,Z6843,Z2807,Z2807⟩,⟨Z3868,(R (R Z7477 u77 77) u123 123),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4926,Z7733,(R u3 Z318 3)⟩,⟨(R u96 Z1445 96),Z5561,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R (R Z6324 u77 77) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,(R Z7081 u77 77),Z3121,Z3121⟩⟩,⟨⟨Z697,Z5095,Z697,Z697⟩,⟨(R u32 Z1636 32),Z5750,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),Z6534,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3432,(R (R Z7258 u74 74) u105 105),Z3432,Z3432⟩⟩,⟨⟨Z1016,Z5252,Z1016,Z1016⟩,⟨Z1866,Z5867,Z1866,Z1866⟩,⟨Z2676,Z6721,Z2676,Z2676⟩,⟨Z3675,(R Z7372 u75 75),Z3675,Z3675⟩⟩,⟨⟨Z1180,Z5410,Z1180,Z1180⟩,⟨Z2019,(R Z6112 u77 77),Z2019,Z2019⟩,⟨Z2832,(R Z6868 u105 105),Z2832,Z2832⟩,⟨Z4736,Z7525,Z4736,Z4736⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4783,(R Z7576 u123 123),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1215 32),Z5463,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z6156,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2888,(R (R Z6925 u75 75) u105 105),Z2888,Z2888⟩⟩,⟨⟨Z382,Z5002,(R Z7781 u105 105),Z382⟩,⟨(R u89 Z1510 89),Z5652,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2329,Z6378,Z2329,Z2329⟩,⟨Z3208,(R Z7143 u123 123),Z3208,Z3208⟩⟩,⟨⟨(R Z774 u77 77),Z5143,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5794,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6594 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3496,(R (R Z7301 u75 75) u77 77),Z3496,Z3496⟩⟩,⟨⟨Z1070,Z5287,Z1070,Z1070⟩,⟨Z1932,Z5982,Z1932,Z1932⟩,⟨Z2754,(R Z6770 u75 75),Z2754,Z2754⟩,⟨Z3794,(R (R Z7416 u77 77) u105 105),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4863,(R Z7613 u105 105),(R (R Z191 u66 66) u67 67)⟩,⟨(R u89 (R u73 Z1283 73) 89),Z5486,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R Z2162 u58 58),(R Z6240 u75 75),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7002 u105 105),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z519,Z5056,(R (R Z7821 u105 105) u123 123),Z519⟩,⟨(R u96 Z1558 96),Z5700,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),(R Z6421 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7179 u74 74) u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z5173,Z920,Z920⟩,⟨Z1808,Z5826,Z1808,Z1808⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6630 u105 105),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3564,(R Z7326 u75 75),Z3564,Z3564⟩⟩,⟨⟨Z1124,Z5333,Z1124,Z1124⟩,⟨Z1966,(R Z6024 u123 123),Z1966,Z1966⟩,⟨Z2779,(R Z6799 u105 105),Z2779,Z2779⟩,⟨Z3831,(R Z7453 u77 77),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4910,(R Z7658 u123 123),(R (R Z295 u66 66) u69 69)⟩,⟨Z1380,Z5531,Z1380,Z1380⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R Z6286 u75 75) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,⟨(R u122 Z3092 122),(R (R Z7053 u75 75) u77 77),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z634,Z5072,Z634,Z634⟩,⟨(R u96 Z1602 96),Z5730,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),Z6462,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3375,(R (R Z7213 u74 74) u123 123),Z3375,Z3375⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5217,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1846,Z5853,Z1846,Z1846⟩,⟨(R (R Z2651 u50 50) u51 51),Z6676,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3641,(R Z7358 u75 75),Z3641,Z3641⟩⟩,⟨⟨Z1145,Z5387,Z1145,Z1145⟩,⟨Z1993,Z6070,Z1993,Z1993⟩,⟨Z2817,(R Z6849 u105 105),Z2817,Z2817⟩,⟨Z3876,(R Z7485 u77 77),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z336,Z4936,(R Z7741 u105 105),Z336⟩,⟨(R u96 Z1456 96),Z5565,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),(R (R Z6342 u77 77) u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3147,(R Z7093 u123 123),Z3147,Z3147⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5101,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1644 96),Z5760,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),Z6548,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3437,(R (R Z7270 u74 74) u123 123),Z3437,Z3437⟩⟩,⟨⟨Z1021,Z5257,Z1021,Z1021⟩,⟨(R (R Z1892 u33 33) u53 53),Z5872,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2680,(R Z6732 u75 75),Z2680,Z2680⟩,⟨Z3684,(R (R Z7377 u75 75) u105 105),Z3684,Z3684⟩⟩,⟨⟨Z1187,Z5415,Z1187,Z1187⟩,⟨Z2025,Z6120,Z2025,Z2025⟩,⟨Z2836,(R Z6883 u123 123),Z2836,Z2836⟩,⟨Z4744,(R Z7532 u105 105),Z4744,Z4744⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4793,Z7596,Z141⟩,⟨(R u32 Z1221 32),Z5471,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z6168,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R Z6939 u77 77) u105 105),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z391,Z5015,Z7790,Z391⟩,⟨(R u32 Z1522 32),Z5671,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2344 u77 77) u105 105),Z6388,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3232,(R Z7153 u105 105),Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5147,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,Z5807,Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6599,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3512,(R (R Z7306 u75 75) u77 77),Z3512,Z3512⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5299,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1943,Z5996,Z1943,Z1943⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6777 u75 75) u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3816,(R Z7422 u77 77),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z262,Z4876,(R Z7621 u123 123),Z262⟩,⟨Z1307,Z5495,Z1307,Z1307⟩,⟨Z2189,(R Z6254 u75 75),Z2189,Z2189⟩,⟨(R u122 Z2998 122),(R Z7014 u123 123),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z531,Z5060,(R Z7826 u105 105),Z531⟩,⟨Z1570,Z5706,Z1570,Z1570⟩,⟨(R u112 Z2385 112),Z6426,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7183 u74 74) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5184,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5830,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2605 113),(R Z6640 u105 105),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,(R Z7333 u75 75),Z3614,Z3614⟩⟩,⟨⟨Z1128,Z5358,Z1128,Z1128⟩,⟨Z1970,(R Z6034 u74 74),Z1970,Z1970⟩,⟨Z2783,(R Z6811 u105 105),Z2783,Z2783⟩,⟨Z3858,(R (R Z7461 u77 77) u105 105),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z300,Z4914,(R Z7668 u105 105),Z300⟩,⟨(R u32 Z1424 32),Z5541,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2242,(R Z6296 u77 77),Z2242,Z2242⟩,⟨(R u57 Z3106 57),(R Z7060 u75 75),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,Z5081,Z671,Z671⟩,⟨(R u96 Z1606 96),Z5738,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),Z6470,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,(R (R Z7225 u74 74) u123 123),Z3393,Z3393⟩⟩,⟨⟨Z992,Z5225,Z992,Z992⟩,⟨Z1852,Z5857,Z1852,Z1852⟩,⟨Z2662,(R Z6694 u123 123),Z2662,Z2662⟩,⟨Z3660,(R (R Z7363 u75 75) u105 105),Z3660,Z3660⟩⟩,⟨⟨Z1160,Z5393,Z1160,Z1160⟩,⟨Z2002,Z6082,Z2002,Z2002⟩,⟨Z2821,(R Z6856 u105 105),Z2821,Z2821⟩,⟨Z3880,(R Z7494 u105 105),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4953,(R Z7749 u105 105),(R (R Z349 u67 67) u69 69)⟩,⟨Z1474,Z5576,Z1474,Z1474⟩,⟨(R u112 Z2285 112),Z6350,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3154 u121 121),(R Z7105 u123 123),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z735,Z5110,Z735,Z735⟩,⟨(R u96 Z1648 96),Z5770,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),Z6566,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3447,(R (R (R Z7276 u74 74) u105 105) u123 123),Z3447,Z3447⟩⟩,⟨⟨Z1029,Z5261,Z1029,Z1029⟩,⟨Z1899,Z5922,Z1899,Z1899⟩,⟨(R u113 Z2714 113),Z6747,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3704,(R (R Z7382 u75 75) u105 105),Z3704,Z3704⟩⟩,⟨⟨Z1193,Z5423,Z1193,Z1193⟩,⟨(R u48 Z2038 48),Z6132,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2841,Z6891,Z2841,Z2841⟩,⟨Z4752,(R Z7537 u123 123),Z4752,Z4752⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4816,Z7601,Z160⟩,⟨(R u96 Z1236 96),Z5476,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u57 Z2089 57),(R Z6202 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 Z2984 122),(R Z6964 u105 105),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z471,Z5032,(R Z7797 u105 105),Z471⟩,⟨(R u32 Z1533 32),Z5686,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z6402,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3252,(R Z7161 u123 123),Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5152,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5812,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2549 113),Z6606,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3522,(R (R Z7313 u75 75) u105 105),Z3522,Z3522⟩⟩,⟨⟨Z1101,Z5305,Z1101,Z1101⟩,⟨Z1953,Z6005,Z1953,Z1953⟩,⟨Z2769,(R Z6783 u77 77),Z2769,Z2769⟩,⟨Z3823,(R Z7428 u77 77),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4893,Z7643,(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 Z1335 89),Z5502,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2202,(R (R Z6265 u75 75) u105 105),Z2202,Z2202⟩,⟨Z3006,(R Z7021 u105 105),Z3006,Z3006⟩⟩,⟨⟨Z591,Z5064,Z591,Z591⟩,⟨(R u32 Z1576 32),Z5713,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),Z6434,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,(R (R Z7190 u74 74) u77 77),Z3324,Z3324⟩⟩,⟨⟨Z941,Z5191,Z941,Z941⟩,⟨Z1828,Z5835,Z1828,Z1828⟩,⟨(R Z2626 u123 123),Z6656,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3618,(R Z7337 u75 75),Z3618,Z3618⟩⟩,⟨⟨Z1137,Z5371,Z1137,Z1137⟩,⟨Z1974,Z6048,Z1974,Z1974⟩,⟨Z2787,(R Z6827 u123 123),Z2787,Z2787⟩,⟨Z3862,(R (R Z7469 u77 77) u105 105),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z308,Z4919,(R Z7676 u123 123),Z308⟩,⟨(R u32 Z1431 32),Z5550,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R Z6312 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3112 57),(R Z7067 u75 75),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z679,Z5087,Z679,Z679⟩,⟨(R u32 Z1628 32),Z5744,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),Z6478,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3399,(R (R Z7236 u74 74) u123 123),Z3399,Z3399⟩⟩,⟨⟨Z1004,Z5231,Z1004,Z1004⟩,⟨Z1857,Z5861,Z1857,Z1857⟩,⟨Z2672,(R Z6710 u123 123),Z2672,Z2672⟩,⟨Z3666,(R (R Z7368 u75 75) u123 123),Z3666,Z3666⟩⟩,⟨⟨Z1173,Z5404,Z1173,Z1173⟩,⟨Z2014,(R Z6096 u123 123),Z2014,Z2014⟩,⟨Z2828,(R Z6863 u105 105),Z2828,Z2828⟩,⟨Z3885,(R Z7505 u105 105),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z359,Z4969,(R Z7761 u123 123),Z359⟩,⟨(R Z1488 u25 25),Z5582,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2302,Z6362,Z2302,Z2302⟩,⟨(R Z3179 u58 58),Z7113,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z739,Z5122,Z739,Z739⟩,⟨(R u96 Z1652 96),Z5778,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),(R Z6574 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,(R (R Z7292 u74 74) u123 123),Z3456,Z3456⟩⟩,⟨⟨Z1040,Z5265,Z1040,Z1040⟩,⟨(R (R Z1919 u69 69) u97 97),Z5958,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),(R Z6751 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3756,(R (R Z7393 u75 75) u123 123),Z3756,Z3756⟩⟩,⟨⟨Z1198,Z5430,Z1198,Z1198⟩,⟨(R u48 Z2045 48),Z6140,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2862,(R (R Z6901 u74 74) u75 75),Z2862,Z2862⟩,⟨Z4767,(R Z7547 u105 105),Z4767,Z4767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4776,Z7556,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1206 32),Z5455,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),Z6150,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2870,(R Z6920 u75 75),Z2870,Z2870⟩⟩,⟨⟨Z378,Z4998,(R Z7777 u105 105),Z378⟩,⟨(R u89 Z1503 89),Z5621,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2313,Z6372,Z2313,Z2313⟩,⟨(R u122 Z3189 122),Z7133,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5139,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1657 96),Z5787,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),Z6584,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3491,(R (R Z7298 u75 75) u77 77),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5280,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1927,Z5977,Z1927,Z1927⟩,⟨Z2748,(R (R Z6764 u75 75) u77 77),Z2748,Z2748⟩,⟨Z3762,(R (R Z7404 u77 77) u105 105),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4854,(R Z7610 u123 123),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z5482,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2151,(R Z6230 u74 74),Z2151,Z2151⟩,⟨(R u122 Z2991 122),(R Z6994 u105 105),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5050,(R Z7810 u123 123),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),Z5697,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),Z6416,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7174 u74 74) u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5160,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5823,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2554 113),(R Z6622 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3533,(R Z7320 u75 75),Z3533,Z3533⟩⟩,⟨⟨Z1119,Z5322,Z1119,Z1119⟩,⟨Z1959,Z6014,Z1959,Z1959⟩,⟨Z2776,(R (R Z6791 u77 77) u123 123),Z2776,Z2776⟩,⟨Z3828,(R (R Z7446 u77 77) u105 105),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z289,Z4903,Z7654,Z289⟩,⟨(R u122 Z1348 122),Z5524,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2209,(R Z6272 u75 75),Z2209,Z2209⟩,⟨(R Z3074 u58 58),(R Z7040 u74 74),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z621,Z5069,Z621,Z621⟩,⟨(R u96 Z1599 96),Z5726,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),Z6456,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R Z7206 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z971,Z5203,Z971,Z971⟩,⟨Z1843,Z5848,Z1843,Z1843⟩,⟨Z2648,Z6670,Z2648,Z2648⟩,⟨Z3635,(R (R Z7355 u75 75) u105 105),Z3635,Z3635⟩⟩,⟨⟨Z1142,Z5380,Z1142,Z1142⟩,⟨Z1990,Z6062,Z1990,Z1990⟩,⟨(R (R Z2808 u51 51) u53 53),Z6844,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3873,(R Z7478 u77 77),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z320,Z4928,(R Z7734 u105 105),Z320⟩,⟨(R u96 Z1446 96),Z5562,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R Z6328 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3133,Z7083,Z3133,Z3133⟩⟩,⟨⟨Z717,Z5097,Z717,Z717⟩,⟨(R u32 Z1638 32),Z5751,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),Z6536,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3433,(R (R Z7263 u74 74) u123 123),Z3433,Z3433⟩⟩,⟨⟨Z1017,Z5253,Z1017,Z1017⟩,⟨Z1869,Z5869,Z1869,Z1869⟩,⟨Z2677,Z6722,Z2677,Z2677⟩,⟨Z3677,(R Z7373 u75 75),Z3677,Z3677⟩⟩,⟨⟨Z1184,Z5411,Z1184,Z1184⟩,⟨Z2021,Z6114,Z2021,Z2021⟩,⟨Z2833,(R Z6872 u123 123),Z2833,Z2833⟩,⟨Z4741,(R Z7529 u123 123),Z4741,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4789,(R Z7590 u105 105),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1216 32),Z5464,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),(R Z6162 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2890,(R Z6926 u75 75),Z2890,Z2890⟩⟩,⟨⟨Z383,Z5007,(R Z7785 u123 123),Z383⟩,⟨(R Z1516 u77 77),Z5658,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2335,Z6380,Z2335,Z2335⟩,⟨Z3211,(R Z7145 u105 105),Z3211,Z3211⟩⟩,⟨⟨Z777,Z5144,Z777,Z777⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5798,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z6596 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,(R (R Z7302 u75 75) u77 77),Z3500,Z3500⟩⟩,⟨⟨Z1077,Z5293,Z1077,Z1077⟩,⟨Z1934,Z5990,Z1934,Z1934⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6771 u75 75),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3810,(R Z7418 u77 77),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4865,(R Z7614 u105 105),(R Z193 u66 66)⟩,⟨(R u89 (R u73 Z1286 73) 89),Z5487,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u122 Z2176 122),(R Z6242 u75 75),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7004,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R u3 Z520 3),Z5057,(R Z7822 u105 105),(R u3 Z520 3)⟩,⟨(R u96 Z1559 96),Z5701,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),(R Z6422 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7180 u74 74) u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z922,Z5174,Z922,Z922⟩,⟨(R (R Z1813 u67 67) u97 97),Z5827,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2558 113),(R Z6632 u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,(R Z7327 u75 75),Z3566,Z3566⟩⟩,⟨⟨Z1125,Z5334,Z1125,Z1125⟩,⟨Z1967,Z6026,Z1967,Z1967⟩,⟨Z2780,Z6800,Z2780,Z2780⟩,⟨Z3832,(R (R Z7454 u77 77) u105 105),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4911,(R Z7660 u105 105),(R (R Z296 u66 66) u69 69)⟩,⟨(R u89 Z1388 89),Z5537,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R Z6288 u75 75) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123)⟩,⟨(R u122 Z3094 122),(R Z7054 u75 75),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5077,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z5731,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),Z6464,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3376,(R Z7219 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5221,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1847,Z5854,Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6684 u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3644,(R (R Z7360 u75 75) u123 123),Z3644,Z3644⟩⟩,⟨⟨Z1146,Z5388,Z1146,Z1146⟩,⟨Z1996,Z6072,Z1996,Z1996⟩,⟨Z2818,Z6851,Z2818,Z2818⟩,⟨Z3877,(R (R Z7488 u77 77) u123 123),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z346,Z4940,(R Z7746 u123 123),Z346⟩,⟨(R u96 Z1457 96),Z5568,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R (R Z6344 u77 77) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3151,Z7098,Z3151,Z3151⟩⟩,⟨⟨(R Z721 u77 77),Z5104,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1645 96),Z5764,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),Z6552,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3439,(R (R Z7272 u74 74) u105 105),Z3439,Z3439⟩⟩,⟨⟨Z1022,Z5258,Z1022,Z1022⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5879,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),Z6739,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3697,(R (R Z7378 u75 75) u105 105),Z3697,Z3697⟩⟩,⟨⟨Z1188,Z5416,Z1188,Z1188⟩,⟨Z2027,Z6122,Z2027,Z2027⟩,⟨Z2837,(R Z6885 u75 75),Z2837,Z2837⟩,⟨Z4745,Z7533,Z4745,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4797,Z7597,(R u3 Z146 3)⟩,⟨(R u96 Z1229 96),Z5472,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),(R Z6182 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z6950,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z403,Z5017,(R Z7792 u123 123),Z403⟩,⟨(R u32 Z1523 32),Z5679,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2345 u77 77),(R Z6396 u123 123),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3234,(R Z7154 u105 105),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5149,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1750,Z5809,Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6600,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3517,(R Z7307 u75 75),Z3517,Z3517⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5302,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1948,Z5998,Z1948,Z1948⟩,⟨Z2763,(R Z6778 u75 75),Z2763,Z2763⟩,⟨Z3817,(R Z7425 u77 77),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z263,Z4883,(R Z7625 u123 123),Z263⟩,⟨Z1324,Z5497,Z1324,Z1324⟩,⟨Z2191,(R Z6258 u75 75),Z2191,Z2191⟩,⟨(R u57 Z3000 57),(R Z7016 u105 105),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z567,Z5061,(R (R Z7828 u105 105) u123 123),Z567⟩,⟨(R u32 Z1573 32),Z5707,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z6428,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3318,(R (R (R Z7186 u74 74) u75 75) u123 123),Z3318,Z3318⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5185,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1818,Z5831,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R Z6648 u105 105) u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,(R Z7334 u75 75),Z3615,Z3615⟩⟩,⟨⟨Z1129,Z5362,Z1129,Z1129⟩,⟨Z1971,(R Z6038 u75 75),Z1971,Z1971⟩,⟨Z2784,Z6813,Z2784,Z2784⟩,⟨Z3859,(R (R Z7466 u77 77) u123 123),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4915,(R Z7669 u105 105),(R u3 Z305 3)⟩,⟨(R u32 Z1425 32),Z5543,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),(R Z6300 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,(R (R Z7061 u75 75) u105 105),Z3108,Z3108⟩⟩,⟨⟨Z676,Z5082,Z676,Z676⟩,⟨(R u96 Z1607 96),Z5741,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),Z6472,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,(R Z7226 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z993,Z5227,Z993,Z993⟩,⟨Z1853,Z5858,Z1853,Z1853⟩,⟨Z2664,(R Z6696 u123 123),Z2664,Z2664⟩,⟨Z3661,(R Z7364 u75 75),Z3661,Z3661⟩⟩,⟨⟨Z1161,Z5394,Z1161,Z1161⟩,⟨Z2004,Z6084,Z2004,Z2004⟩,⟨Z2822,Z6859,Z2822,Z2822⟩,⟨Z3881,(R Z7499 u123 123),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4957,(R Z7750 u105 105),(R Z350 u69 69)⟩,⟨Z1480,Z5577,Z1480,Z1480⟩,⟨(R u112 Z2286 112),Z6352,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3156 u121 121),Z7106,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z736,Z5111,Z736,Z736⟩,⟨(R u96 Z1649 96),Z5772,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2472 112),Z6568,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3449,(R (R Z7277 u74 74) u105 105),Z3449,Z3449⟩⟩,⟨⟨Z1031,Z5262,Z1031,Z1031⟩,⟨Z1905,Z5934,Z1905,Z1905⟩,⟨(R u113 Z2718 113),(R (R Z6748 u74 74) u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3708,(R Z7383 u75 75),Z3708,Z3708⟩⟩,⟨⟨Z1195,Z5424,Z1195,Z1195⟩,⟨(R u48 Z2039 48),Z6134,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2843,(R Z6894 u105 105),Z2843,Z2843⟩,⟨Z4757,(R Z7539 u105 105),Z4757,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4818,(R Z7603 u123 123),Z161⟩,⟨(R u96 Z1238 96),Z5477,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u57 Z2095 57),(R (R Z6208 u74 74) u105 105),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 Z2985 122),Z6966,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z472,Z5038,(R Z7798 u105 105),Z472⟩,⟨(R u32 Z1534 32),Z5692,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z6404,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3260 u123 123),(R Z7165 u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5153,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z5813,Z1765,Z1765⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6608,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3524,(R Z7314 u75 75),Z3524,Z3524⟩⟩,⟨⟨Z1102,Z5306,Z1102,Z1102⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨Z2770,(R Z6784 u77 77),Z2770,Z2770⟩,⟨Z3824,(R Z7430 u77 77),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4898,(R Z7645 u105 105),(R (R Z270 u2 2) u5 5)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5503,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2203,(R (R Z6266 u75 75) u105 105),Z2203,Z2203⟩,⟨Z3009,(R Z7029 u123 123),Z3009,Z3009⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5065,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1578 32),Z5715,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),Z6436,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,(R (R (R Z7195 u74 74) u77 77) u105 105),Z3328,Z3328⟩⟩,⟨⟨(R u3 Z942 3),Z5192,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1830,Z5836,Z1830,Z1830⟩,⟨Z2628,Z6658,Z2628,Z2628⟩,⟨Z3619,(R (R Z7341 u75 75) u123 123),Z3619,Z3619⟩⟩,⟨⟨Z1138,Z5372,Z1138,Z1138⟩,⟨Z1975,Z6050,Z1975,Z1975⟩,⟨Z2795,Z6839,Z2795,Z2795⟩,⟨Z3863,(R (R Z7470 u77 77) u105 105),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z309,Z4920,(R Z7680 u123 123),Z309⟩,⟨(R u32 Z1432 32),Z5555,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z6316 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,(R Z7070 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z680,Z5089,Z680,Z680⟩,⟨(R u32 Z1629 32),Z5745,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),Z6480,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3412,(R (R Z7250 u74 74) u105 105),Z3412,Z3412⟩⟩,⟨⟨Z1005,Z5236,Z1005,Z1005⟩,⟨Z1859,Z5862,Z1859,Z1859⟩,⟨Z2673,(R Z6712 u123 123),Z2673,Z2673⟩,⟨Z3668,(R Z7369 u75 75),Z3668,Z3668⟩⟩,⟨⟨Z1175,Z5405,Z1175,Z1175⟩,⟨Z2015,Z6098,Z2015,Z2015⟩,⟨Z2829,(R Z6864 u105 105),Z2829,Z2829⟩,⟨Z3886,(R Z7510 u123 123),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z365,Z4971,(R Z7768 u123 123),Z365⟩,⟨(R Z1489 u25 25),Z5584,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2304,Z6364,Z2304,Z2304⟩,⟨(R Z3180 u58 58),Z7114,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z740,Z5127,Z740,Z740⟩,⟨(R u96 Z1653 96),Z5783,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),(R Z6576 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3460,(R (R Z7293 u75 75) u77 77),Z3460,Z3460⟩⟩,⟨⟨Z1041,Z5266,Z1041,Z1041⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5966 u75 75),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2725 113),(R Z6755 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3758,(R Z7394 u75 75),Z3758,Z3758⟩⟩,⟨⟨Z1199,Z5436,Z1199,Z1199⟩,⟨(R u48 Z2047 48),(R Z6142 u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2864,(R (R Z6910 u74 74) u105 105),Z2864,Z2864⟩,⟨Z4769,(R Z7548 u105 105),Z4769,Z4769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30658 ok30658)
