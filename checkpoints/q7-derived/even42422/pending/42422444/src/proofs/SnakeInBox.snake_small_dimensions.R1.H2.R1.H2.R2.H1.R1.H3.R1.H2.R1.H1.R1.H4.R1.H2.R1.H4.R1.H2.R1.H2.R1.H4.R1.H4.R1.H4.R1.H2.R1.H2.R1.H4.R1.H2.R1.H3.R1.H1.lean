import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s44376 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 13872528070710259515480) (lf 945830694041993224) (lf 1138821)) (node (lf 160532187643941) (lf 3359103) (lf 1071986461069115462) (lf 160532187643941)) (node (lf 12684992669) (lf 9297996768450533867548) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 639588115115261964) (lf 1794139) (lf 1794139))) (node (node (lf 95117487743109) (lf 140204578824415) (lf 945833992576876558) (lf 95117487743109)) (node (lf 1053937981860438154) (lf 981897981551394894) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 125908377247941) (lf 9298086841542593069086) (lf 125908377247941) (lf 125908377247941)) (node (lf 105785658223678075989245982) (lf 1157532866306408468) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 679963) (lf 3260709) (lf 7748398207562563272730) (lf 679963)) (node (lf 1450033) (lf 7379508356586416799760) (lf 1450033) (lf 1450033)) (node (lf 130306960629963) (lf 9372080991117006307372) (lf 130306960629963) (lf 130306960629963)) (node (lf 136355549839528) (lf 1157518573862993958) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 120409073885339) (lf 3490127) (lf 945847186716409894) (lf 120409073885339)) (node (lf 16577454263) (lf 7600833261072361553944) (lf 16577454263) (lf 16577454263)) (node (lf 120410953392339) (lf 9298086864632337252424) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144046262788374702) (lf 945866977925742625) (lf 1144046262788374702) (lf 1144046262788374702)))) (node (node (node (lf 22541666230281) (lf 1702429936701104218) (lf 6125057699778824273932) (lf 22541666230281)) (node (lf 3154452519) (lf 878304192119652376) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 8043537107742221467678) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 1157532865769537548) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 25840603766799) (lf 2105585) (lf 6125057704176870785044) (lf 25840603766799)) (node (lf 103915460059301) (lf 5829855753602429288464) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933166964805) (lf 7527109343968265453608) (lf 48933166964805) (lf 48933166964805)) (node (lf 761889) (lf 747682203089248282) (lf 761889) (lf 761889))) (node (node (lf 117110136316053) (lf 3375405) (lf 9076707896060143026202) (lf 117110136316053)) (node (lf 16174686381) (lf 9371864802941729341456) (lf 16174686381) (lf 16174686381)) (node (lf 44535523139599) (lf 9371927869829187059758) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 1098969576328445985) (lf 1941613) (lf 1941613))) (node (node (lf 85835946946058649289785356) (lf 3440993) (lf 9224317884044176670758) (lf 85835946946058649289785356)) (node (lf 12416622761) (lf 7822257240352062128152) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771155) (lf 9372081008709192351820) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507191877809) (lf 1126015363751493665) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 110512261243017) (lf 1144052309766652090) (lf 945832893065248780) (lf 110512261243017)) (node (lf 92919941079177) (lf 878304192522305566) (lf 92919941079177) (lf 92919941079177)) (node (lf 1056825) (lf 7822203200455068467230) (lf 1056825) (lf 1056825)) (node (lf 9224371956382669815962) (lf 1157509776159227918) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 113811198697611) (lf 3244301) (lf 882786895523250196) (lf 113811198697611)) (node (lf 8707709976289488486540) (lf 6641530507245635469328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 181425459003467) (lf 7527109346167288709164) (lf 181425459003467) (lf 181425459003467)) (node (lf 1777825) (lf 945844442769276954) (lf 1777825) (lf 1777825))) (node (node (lf 117659959279768) (lf 3506491) (lf 882795691616272420) (lf 117659959279768)) (node (lf 12416622741) (lf 6862891440528599253016) (lf 12416622741) (lf 12416622741)) (node (lf 131405532717199) (lf 9371846809433940754486) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 1098971775351734305) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8117414157133615939732) (lf 3441009) (lf 1062942977796128810) (lf 8117414157133615939732)) (node (lf 12685107371) (lf 9372026936926361485336) (lf 12685107371) (lf 12685107371)) (node (lf 9003002017000365523092) (lf 9372026973210245202010) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 1157562559563251828) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 7453250302387237781643) (lf 139104664395965) (lf 6272640660667535507470) (lf 7453250302387237781643)) (node (lf 1342104577880981547) (lf 927848737836482614) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 2105521) (lf 8043618172535514284062) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 1157560353694859278) (lf 16980353237) (lf 16980353237))) (node (node (lf 82209907429036952849055752) (lf 3490073) (lf 6272631660065350516762) (lf 82209907429036952849055752)) (node (lf 131403519221903) (lf 6862900443329807499280) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162635) (lf 9298086849239174463532) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443547813) (lf 1157532867380150308) (lf 16443547813) (lf 16443547813))) (node (node (lf 1269787) (lf 3211591) (lf 7453250308979743342630) (lf 1269787)) (node (lf 1396149973103861798) (lf 7379409281792660979736) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 7583965201) (lf 9298086856935755857978) (lf 7583965201) (lf 7583965201)) (node (lf 69826572574799) (lf 1157562556342026308) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12819095695) (lf 3506553) (lf 1062957271447289924) (lf 12819095695)) (node (lf 1548349) (lf 9371657643955939688476) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 725160912994074632) (lf 5973385289) (lf 5973385289)) (node (lf 69827109511223) (lf 693629114103578632) (lf 69827109511223) (lf 69827109511223))))) (node (node (node (node (lf 9463472261) (lf 16712130805) (lf 1107960283043250184) (lf 9463472261)) (node (lf 125905692598437) (lf 3506559) (lf 1099009158747635782) (lf 125905692598437)) (node (lf 4228341815) (lf 8043699236229295472668) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195851) (lf 1157506477490077708) (lf 67626341195851) (lf 67626341195851))) (node (node (lf 112711552868493) (lf 140204310388927) (lf 1107963581578133518) (lf 112711552868493)) (node (lf 26941055131685) (lf 981901280086278228) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 8855419026968287068190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070879) (lf 1157536164841340948) (lf 14967070879) (lf 14967070879))) (node (node (lf 3557007381) (lf 3375401) (lf 9076563780872066908186) (lf 3557007381)) (node (lf 7583703087) (lf 7822257235954015617040) (lf 7583703087) (lf 7583703087)) (node (lf 114912724033677) (lf 8043618181331607306286) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664285675688) (lf 91264163037217) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 120409073868939) (lf 3391829) (lf 1107976775717666854) (lf 120409073868939)) (node (lf 8120639543) (lf 8855211858086892765208) (lf 8120639543) (lf 8120639543)) (node (lf 119861130453186) (lf 8855365009061525962828) (lf 119861130453186) (lf 119861130453186)) (node (lf 1974385) (lf 1071967769371164705) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1188972293469110281) (lf 140204713140459) (lf 7231871351402665394188) (lf 1188972293469110281)) (node (lf 11678318759) (lf 963877532842246168) (lf 11678318759) (lf 11678318759)) (node (lf 12819226783) (lf 7527046288075924013086) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356819) (lf 1157536164304470028) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 1215997190170869775) (lf 3350935) (lf 7231871355800711905300) (lf 1215997190170869775)) (node (lf 130304812884139) (lf 6641512492847125954576) (lf 130304812884139) (lf 130304812884139)) (node (lf 12101460473106039078920) (lf 9371864816135868874792) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 106390194915959185433296928) (lf 765696601867165722) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 117110136283269) (lf 3506477) (lf 747687702794911780) (lf 117110136283269)) (node (lf 12550856885) (lf 9298113855443775946768) (lf 12550856885) (lf 12550856885)) (node (lf 52232104534031) (lf 9372080992216517935150) (lf 52232104534031) (lf 52232104534031)) (node (lf 68726792233005) (lf 1125991174965772326) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 85837127663781805736230924) (lf 3539297) (lf 9224434977634488516646) (lf 85837127663781805736230924)) (node (lf 16711622825) (lf 7822320290746845429784) (lf 16711622825) (lf 16711622825)) (node (lf 121510330785941) (lf 9372026966613175435342) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445818464107209818288) (lf 1099008059235991585) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 900812294652502148) (lf 68727732084797) (lf 1107962482066505740) (lf 900812294652502148)) (node (lf 12416524455) (lf 954870333990141982) (lf 12416524455) (lf 12416524455)) (node (lf 1564857) (lf 9371729702649489375262) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 1157518572252381198) (lf 8389369947) (lf 8389369947))) (node (node (lf 927837190414786698) (lf 3211535) (lf 1062930883168223252) (lf 927837190414786698)) (node (lf 26941189349391) (lf 7526974222785304559632) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813212455051) (lf 8043681230626878980140) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925349) (lf 1071945232335880218) (lf 1925349) (lf 1925349))) (node (node (lf 48932092846101) (lf 3408193) (lf 945846087204782116) (lf 48932092846101)) (node (lf 16443220149) (lf 7822122132363240767512) (lf 16443220149) (lf 16443220149)) (node (lf 1071971074416656526) (lf 9298140897932261146678) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104127590605) (lf 1125993373518610465) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 34636696870927) (lf 3539313) (lf 1125993373518839850) (lf 34636696870927)) (node (lf 138001394393243) (lf 6420178592157042720796) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426781003847) (lf 9372081028500401651824) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 630578719320277000) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 42334217707533) (lf 9445872513899808129212) (lf 7748380186566983991310) (lf 42334217707533)) (node (lf 163831125229611) (lf 918841538850160698) (lf 163831125229611) (lf 163831125229611)) (node (lf 1663171) (lf 9371783745845017919518) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 738671705165406228) (lf 16980353181) (lf 16980353181))) (node (node (lf 97316511015049) (lf 3440925) (lf 6272640667264605274138) (lf 97316511015049)) (node (lf 105015105904783) (lf 7822131135164449013776) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551710733) (lf 9298113870836938735660) (lf 59928551710733) (lf 59928551710733)) (node (lf 909351) (lf 1157536165915082788) (lf 909351) (lf 909351))) (node (node (lf 3959660571) (lf 3490121) (lf 9002776811174164250662) (lf 3959660571)) (node (lf 1396180759832092710) (lf 7895918115857467949080) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 14027448465) (lf 9298122885732774887482) (lf 14027448465) (lf 14027448465)) (node (lf 8523735087) (lf 115457378631750) (lf 8523735087) (lf 8523735087))) (node (node (lf 1318945) (lf 3219847) (lf 1126007667170000964) (lf 1318945)) (node (lf 4094074909) (lf 8043555121041219354652) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 747686057956655112) (lf 5973286937) (lf 5973286937)) (node (lf 69826975031351) (lf 7453232278088559411208) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 10000375941) (lf 16712114393) (lf 666609715362562060) (lf 10000375941)) (node (lf 125906229436549) (lf 918841536031588368) (lf 1126034055449444422) (lf 125906229436549)) (node (lf 4228309039) (lf 8043744272225569259548) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 738678858970333196) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 112711552966797) (lf 2105473) (lf 7231817312605183361044) (lf 112711552966797)) (node (lf 59926403915789) (lf 1080983770423492698) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 9298239963929923944478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587343) (lf 1157555956050935828) (lf 17114587343) (lf 17114587343))) (node (node (lf 46731190542357) (lf 3506473) (lf 1062934181703106586) (lf 46731190542357)) (node (lf 7583703081) (lf 7822320286348798918672) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629901) (lf 9371864819434403758126) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 909818389160312865) (lf 15906726059) (lf 15906726059))) (node (node (lf 981886983818403978) (lf 3539285) (lf 8781559997477323096102) (lf 981886983818403978)) (node (lf 3825541145) (lf 7527055291976643887128) (lf 3825541145) (lf 3825541145)) (node (lf 46734814781461) (lf 8855419052257054507084) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132323242032) (lf 1126010965704917025) (lf 13577380161132323242032) (lf 13577380161132323242032)))) (node (node (node (lf 92918464454789) (lf 140204578791643) (lf 8707610877302113878028) (lf 92918464454789)) (node (lf 22542605918217) (lf 900827138327379996) (lf 22542605918217) (lf 22542605918217)) (node (lf 516153) (lf 8043555122140730982430) (lf 516153) (lf 516153)) (node (lf 120410684874907) (lf 1071933684510367756) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 87420906365067) (lf 3514795) (lf 8707610881700160389140) (lf 87420906365067)) (node (lf 130304007577741) (lf 7600743184681767469072) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502109321) (lf 7600842279266732589100) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105567) (lf 882794047985975322) (lf 2105567) (lf 2105567))) (node (node (lf 954862087250813060) (lf 3391797) (lf 8781397866791225835556) (lf 954862087250813060)) (node (lf 1523892) (lf 9372026932528314974224) (lf 1523892) (lf 1523892)) (node (lf 61029271330831) (lf 8855392017465150701620) (lf 61029271330831) (lf 61029271330831)) (node (lf 1639378441399271468) (lf 93463186325537) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 103914386186381) (lf 3260781) (lf 9076897053841562697766) (lf 103914386186381)) (node (lf 67624059232299) (lf 9371846792941266337816) (lf 67624059232299) (lf 67624059232299)) (node (lf 119311307415701) (lf 9298239993616737894484) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528305913909) (lf 1126029657402867745) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11476770955) (lf 114852675792889672658288700) (lf 6124985643284297842702) (lf 11476770955)) (node (lf 101716168319113) (lf 927848736896958504) (lf 101716168319113) (lf 101716168319113)) (node (lf 1548473) (lf 8855247890182446678046) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 141296774201358) (lf 8389369933) (lf 8389369933))) (node (node (lf 9346855575561) (lf 3440913) (lf 1125981278890934292) (lf 9346855575561)) (node (lf 61026049777679) (lf 8043483056850111528976) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410416439435) (lf 8043699245025388494892) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941733) (lf 1107974029354909722) (lf 1941733) (lf 1941733))) (node (node (lf 84628054252200188107194376) (lf 3522881) (lf 1107975676206039076) (lf 84628054252200188107194376)) (node (lf 101716973625493) (lf 9150287705672744402968) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436465229) (lf 9372080996614564446262) (lf 5436465229) (lf 5436465229)) (node (lf 8855504637150434525356) (lf 909834881834975265) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10551960966121102983182) (lf 3309941) (lf 9002920928561263624234) (lf 10551960966121102983182)) (node (lf 105015911211163) (lf 7526983236581629083676) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068499) (lf 88520619204628) (lf 135804653068499) (lf 135804653068499)) (node (lf 1135043461982748852) (lf 6124985639985762959368) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1207006484530167821) (lf 69827243663455) (lf 9076545759876487626766) (lf 1207006484530167821)) (node (lf 102815948431499) (lf 927851487487967304) (lf 102815948431499) (lf 102815948431499)) (node (lf 1459212463857270853) (lf 9150485867354883948574) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 747686058761961492) (lf 8523604059) (lf 8523604059))) (node (node (lf 114910844559501) (lf 3359007) (lf 7748380193164053757978) (lf 114910844559501)) (node (lf 131403384938639) (lf 9297870661063897497616) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 9371909854331165917228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1612353545167224870) (lf 1071946878649925665) (lf 1612353545167224870) (lf 1612353545167224870))) (node (node (lf 6107160603) (lf 3244363) (lf 7453367402570055188518) (lf 6107160603)) (node (lf 12416639143) (lf 9297870665461944008728) (lf 12416639143) (lf 12416639143)) (node (lf 16174948553) (lf 9298140900131284402234) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735759) (lf 130849266253857) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 270353) (lf 3342715) (lf 1098989367538040902) (lf 270353)) (node (lf 8389107741) (lf 7379481341585722294300) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 74775448305672) (lf 16711885015) (lf 16711885015)) (node (lf 140204310192311) (lf 9076545756577952743432) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 13221666949) (lf 69827377979483) (lf 9224038646573628030988) (lf 13221666949)) (node (lf 1026919682362613892) (lf 878287699444989976) (lf 9076870056433054236754) (lf 1026919682362613892)) (node (lf 8523341855) (lf 9371927859933582409756) (lf 8523341855) (lf 8523341855)) (node (lf 104575551798932480008470554) (lf 765700456734605324) (lf 104575551798932480008470554) (lf 104575551798932480008470554))) (node (node (lf 7527046286980976582794) (lf 1056881) (lf 8707556838504631844884) (lf 7527046286980976582794)) (node (lf 90673421238059478307602444) (lf 1135039060579942512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839118407) (lf 7379508369780556333096) (lf 5839118407) (lf 5839118407)) (node (lf 778329) (lf 1157562553120800788) (lf 778329) (lf 778329))) (node (node (lf 99516339658901) (lf 3244331) (lf 1125984577425817626) (lf 99516339658901)) (node (lf 11879702673) (lf 9371846788543219826704) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132620) (lf 9298086850338686091310) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250187) (lf 1157540564095877158) (lf 16846250187) (lf 16846250187))) (node (node (lf 33537051025429) (lf 3318163) (lf 8707809049979369701414) (lf 33537051025429)) (node (lf 12416639157) (lf 9371765728147973521432) (lf 12416639157) (lf 12416639157)) (node (lf 102762089264516544363790356) (lf 9298239989218691383372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 1157555960211685458) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 110512261111941) (lf 1144052860663447738) (lf 9224119711366920847372) (lf 110512261111941)) (node (lf 10920688686960707141640) (lf 981891931620196380) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 499761) (lf 6862972508620426952734) (lf 499761) (lf 499761)) (node (lf 8191345281055680184474) (lf 1157562552583929868) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 113810124972175) (lf 3293449) (lf 9224119715764967358484) (lf 113810124972175)) (node (lf 130304812884109) (lf 8855121781696298680336) (lf 130304812884109) (lf 130304812884109)) (node (lf 972891882211803272) (lf 9150395803058917769260) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105565) (lf 84671052955674) (lf 2105565) (lf 2105565))) (node (node (lf 14429905049) (lf 3277113) (lf 7231889378995314442276) (lf 14429905049)) (node (lf 64324987297813) (lf 6198808653873847435288) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858300559) (lf 9372026952319524274228) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639757) (lf 1157540564364312618) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 121508719730837) (lf 3309935) (lf 7453367404769078444074) (lf 121508719730837)) (node (lf 67624193450011) (lf 9371864807339775852568) (lf 67624193450011) (lf 67624193450011)) (node (lf 9003002018649834406084) (lf 9371927891819419615318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675405039931916340) (lf 1126030756914511905) (lf 1675405039931916340) (lf 1675405039931916340)))) (node (node (node (lf 13624270987) (lf 139105067245789) (lf 6125012664882062114830) (lf 13624270987)) (node (lf 12416524425) (lf 927848737299611694) (lf 12416524425) (lf 12416524425)) (node (lf 1515697) (lf 7379535385880762466334) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 1157554856136638478) (lf 14832853197) (lf 14832853197))) (node (node (lf 44531361898505) (lf 3375385) (lf 9076743921558627172372) (lf 44531361898505)) (node (lf 97318524510351) (lf 6198817656675055681552) (lf 97318524510351) (lf 97318524510351)) (node (lf 8634058123378647646346) (lf 9371864818334892130348) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443613413) (lf 1157516374705487908) (lf 16443613413) (lf 16443613413))) (node (node (lf 14563877001) (lf 3227973) (lf 9003074047650059616292) (lf 14563877001)) (node (lf 134702859460773) (lf 6346391613663047041048) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965261) (lf 9298077849736501100602) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 1157555959272161348) (lf 1957999) (lf 1957999))) (node (node (lf 10671579279) (lf 3408249) (lf 9076870034442821681194) (lf 10671579279)) (node (lf 16845856939) (lf 8043492070646436053020) (lf 16845856939) (lf 16845856939)) (node (lf 1108007568621101266) (lf 141303619682337) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9298276040562678857908) (lf 8781316786604770230280) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 95118293049483) (lf 115457138711704186097745982) (lf 8781415869095107444750) (lf 95118293049483)) (node (lf 129205167055019) (lf 981896882039767116) (lf 129205167055019) (lf 129205167055019)) (node (lf 117111747322053) (lf 9298077834343338311710) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 765700457271476244) (lf 6376054815) (lf 6376054815))) (node (node (lf 7674638256168252850312) (lf 3522847) (lf 9076545766473557393434) (lf 7674638256168252850312)) (node (lf 8781442908838841073806) (lf 8043555114444149587984) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 9298239971626505338924) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712081577) (lf 1125990077601628196) (lf 16712081577) (lf 16712081577))) (node (node (lf 102815008792731) (lf 3391821) (lf 9002893904764476096550) (lf 102815008792731)) (node (lf 1499303) (lf 6420241640352802766872) (lf 1499303) (lf 1499303)) (node (lf 50033618231379) (lf 9372080998813587701818) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773485231) (lf 135250735710278) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1319057) (lf 3441021) (lf 1071972167417741382) (lf 1319057)) (node (lf 16980091067) (lf 7600896313666168111132) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 1157555955245629448) (lf 14564368537) (lf 14564368537)) (node (lf 1144050661371592886) (lf 9002776794681489833992) (lf 1144050661371592886) (lf 1144050661371592886)))))) (node (node (node (node (node (lf 1597573) (lf 113643749955258445950812216) (lf 1062924286098456584) (lf 1597573)) (node (lf 160532187676709) (lf 3383707) (lf 1099008059235991622) (lf 160532187676709)) (node (lf 16980091053) (lf 9371783744745506291740) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 725157614727577612) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 112709673787525) (lf 140204578824383) (lf 1062927584633339918) (lf 112709673787525)) (node (lf 1053944578930204810) (lf 1117005970372755534) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 117111747289221) (lf 9371873817837565493278) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070935) (lf 81368558346260) (lf 14967070935) (lf 14967070935))) (node (node (lf 1220629) (lf 3309861) (lf 8707628899397204787226) (lf 1220629)) (node (lf 3288719405) (lf 9371765723749927010320) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849485) (lf 7379508373079091216430) (lf 121509793849485) (lf 121509793849485)) (node (lf 131956697792680) (lf 882796790993436705) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 102815008776331) (lf 3162451) (lf 1062940778772873254) (lf 102815008776331)) (node (lf 16577388711) (lf 7822194189957278826520) (lf 16577388711) (lf 16577388711)) (node (lf 981902380739748034) (lf 9371900862525073948744) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1080995317913600174) (lf 1157540566511796298) (lf 1080995317913600174) (lf 1080995317913600174)))) (node (node (node (lf 40133852274697) (lf 1702429936701104186) (lf 738667309400621068) (lf 40133852274697)) (node (lf 3691372583) (lf 918841536568459288) (lf 3691372583) (lf 3691372583)) (node (lf 12819292335) (lf 6420241643651337650206) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439131) (lf 76970511835148) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 43432789811215) (lf 3187075) (lf 738671707447132180) (lf 43432789811215)) (node (lf 95119232770189) (lf 6198790635077291409424) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 8043618178033072422952) (lf 40136939708425) (lf 40136939708425)) (node (lf 729169) (lf 747686059164614682) (lf 729169) (lf 729169))) (node (node (lf 99516339626117) (lf 3391789) (lf 9076743924857162055706) (lf 99516339626117)) (node (lf 11879653521) (lf 8043708236831480463376) (lf 11879653521) (lf 11879653521)) (node (lf 52232104534087) (lf 9298239972726016966702) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727060930637) (lf 1157559255793827878) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 85837127537679366701088780) (lf 3473761) (lf 8781713119864653971494) (lf 85837127537679366701088780)) (node (lf 12416622745) (lf 7896044216647034552344) (lf 12416622745) (lf 12416622745)) (node (lf 119311307530389) (lf 9298140911126400680014) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175177937) (lf 1157562557281550418) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 756688309946753156) (lf 2072701) (lf 1062926485121712140) (lf 756688309946753156)) (node (lf 11342766245) (lf 900827138461597726) (lf 11342766245) (lf 11342766245)) (node (lf 401441) (lf 8043564129339985739806) (lf 401441) (lf 401441)) (node (lf 1810525) (lf 738678859104550926) (lf 1810525) (lf 1810525))) (node (node (lf 113811198828687) (lf 3260685) (lf 9076680871163843870740) (lf 113811198828687)) (node (lf 8707709974640019669132) (lf 6715317483540607893520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 181425459019851) (lf 7600896322462261133356) (lf 181425459019851) (lf 181425459019851)) (node (lf 2105553) (lf 1157540563290570778) (lf 2105553) (lf 2105553))) (node (node (lf 14362787992) (lf 3522875) (lf 8707745998485074772004) (lf 14362787992)) (node (lf 16443187381) (lf 7379400274593406222360) (lf 16443187381) (lf 16443187381)) (node (lf 131406606491791) (lf 9371864823832450269238) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104396091597) (lf 1157559256062263338) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 8117414157133615939724) (lf 3457393) (lf 1071950177185087530) (lf 8117414157133615939724)) (node (lf 12685107355) (lf 9372080980121890029592) (lf 12685107355) (lf 12685107355)) (node (lf 9003002018649834291348) (lf 9372063002007264231514) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641205941) (lf 1126035157578367094) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1155085) (lf 9445872513900345131228) (lf 7231871352502177021966) (lf 1155085)) (node (lf 1342104577880981547) (lf 954870335600754742) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 2105505) (lf 8855274911780210950174) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 1125977980355747854) (lf 14832803997) (lf 14832803997))) (node (node (lf 79724190736521) (lf 3522841) (lf 738675005982015514) (lf 79724190736521)) (node (lf 105015105904807) (lf 7379409277394614468624) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928551710789) (lf 9371873825534146887724) (lf 59928551710789) (lf 59928551710789)) (node (lf 15369543845) (lf 90164651393057) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080612379) (lf 3227975) (lf 7748398214159633039398) (lf 2080612379)) (node (lf 11437512784544570728486) (lf 7526983234382605828120) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027448525) (lf 9371873833230728282170) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574767) (lf 111055641034785) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14966579343) (lf 3539321) (lf 1071964470836248644) (lf 14966579343)) (node (lf 4094124085) (lf 7379454319987958022172) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 1157506477221642248) (lf 8120901717) (lf 8120901717)) (node (lf 8121147479) (lf 6125057697579801018376) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 10000343173) (lf 136905775554777) (lf 6124958620587021942796) (lf 10000343173)) (node (lf 99517145063557) (lf 3539327) (lf 1108016358136594502) (lf 99517145063557)) (node (lf 4228341807) (lf 9298077833243826683932) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 725164211797442572) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 95118293049477) (lf 9445881521099733975230) (lf 1125977980356050958) (lf 95118293049477)) (node (lf 24741897609229) (lf 1117009268907638868) (lf 24741897609229) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 9150566932148176764958) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 945837291111456788) (lf 14967038159) (lf 14967038159))) (node (node (lf 5704491029) (lf 3408169) (lf 882790194058133530) (lf 5704491029)) (node (lf 3288702993) (lf 8043618164838932889616) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323533) (lf 9297996778346138517550) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 91270270205990) (lf 16040960235) (lf 16040960235))) (node (node (lf 837756402579759242) (lf 3424597) (lf 1125991174495584294) (lf 837756402579759242)) (node (lf 3825639465) (lf 9297933715856727310360) (lf 3825639465) (lf 3825639465)) (node (lf 1744981) (lf 9298086866831360507980) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 1157555959674814538) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1188989886728896521) (lf 139105067163867) (lf 747674508655378444) (lf 1188989886728896521)) (node (lf 12215189671) (lf 981891931351760920) (lf 12215189671) (lf 12215189671)) (node (lf 17114325167) (lf 7600833264370896437278) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066907) (lf 945832893064945676) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1216014782356914191) (lf 3416479) (lf 747678906701889556) (lf 1216014782356914191)) (node (lf 130303739125901) (lf 6862873421732043227152) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399365) (lf 9372026945722454507560) (lf 14027399365) (lf 14027399365)) (node (lf 1827037) (lf 765700457674129434) (lf 1827037) (lf 1827037))) (node (node (lf 810733705035423876) (lf 3359023) (lf 7453232293481722200100) (lf 810733705035423876)) (node (lf 12483739828) (lf 8855419019271705673744) (lf 12483739828) (lf 12483739828)) (node (lf 61028197556239) (lf 9371765743541136310324) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639378441600868428) (lf 1157562554328760358) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 86322065875085) (lf 3424615) (lf 9003083055948826001446) (lf 86322065875085)) (node (lf 16711622809) (lf 8043681219631762702360) (lf 16711622809) (lf 16711622809)) (node (lf 134704470319301) (lf 9372062995410194464846) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 1099008062255956076) (lf 2007157) (lf 2007157)))) (node (node (node (lf 900812294652559497) (lf 68727732019293) (lf 1125976880844423180) (lf 900812294652559497)) (node (lf 11342766217) (lf 981891931754414110) (lf 11342766217) (lf 11342766217)) (node (lf 1564849) (lf 7379508364282998194206) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 882783596853862414) (lf 6241869853) (lf 6241869853))) (node (node (lf 927837191354318991) (lf 3293455) (lf 1071938082557181972) (lf 927837191354318991)) (node (lf 25841409253391) (lf 7600761199080276983824) (lf 25841409253391) (lf 25841409253391)) (node (lf 129207314784459) (lf 9298059827641410191404) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876163) (lf 1157555956453589018) (lf 1876163) (lf 1876163))) (node (node (lf 48932092846089) (lf 3440961) (lf 1062939679261245476) (lf 48932092846089)) (node (lf 12148056213) (lf 7895909108658213191704) (lf 12148056213) (lf 12148056213)) (node (lf 8781650092566125297806) (lf 9371927874227233570870) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127393965) (lf 1157562554597195818) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 52228882915343) (lf 3178869) (lf 7748542331546732412970) (lf 52228882915343)) (node (lf 12819325099) (lf 6641539521041959993372) (lf 12819325099) (lf 12819325099)) (node (lf 135804250415315) (lf 9372081032898448162936) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664330421) (lf 5460875831733246869512) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 42334217805837) (lf 9445872510601273245884) (lf 8707610878401625505806) (lf 42334217805837)) (node (lf 102816082665643) (lf 954870335869190202) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728707) (lf 7822320294045380313118) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 738678859507204116) (lf 1826911) (lf 1826911))) (node (node (lf 114908697059465) (lf 3473693) (lf 7231871359099246788634) (lf 114908697059465)) (node (lf 131404458746027) (lf 7895918111459421437968) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928551661581) (lf 8043744281021662281772) (lf 59928551661581) (lf 59928551661581)) (node (lf 974919) (lf 945846087204503585) (lf 974919) (lf 974919))) (node (node (lf 6107144219) (lf 3539273) (lf 9076563787469136674854) (lf 6107144219)) (node (lf 12416639143) (lf 8043492068447412797464) (lf 12416639143) (lf 12416639143)) (node (lf 14027432137) (lf 9371909862027747311674) (lf 14027432137) (lf 14027432137)) (node (lf 69826438094895) (lf 141301337702470) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 270367) (lf 3244411) (lf 945866977925742662) (lf 270367)) (node (lf 8389107765) (lf 9297933718055750565916) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 765686706262515720) (lf 8120901657) (lf 8120901657)) (node (lf 140204444672215) (lf 7748380183268449107976) (lf 140204444672215) (lf 140204444672215))))) (node (node (node (node (lf 11074117765) (lf 16712114361) (lf 7748299120674179547148) (lf 11074117765)) (node (lf 810742502202318980) (lf 927848735286345744) (lf 1126035154961088582) (lf 810742502202318980)) (node (lf 4228309023) (lf 8855419025868775440412) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694811) (lf 1157515273583230988) (lf 67626072694811) (lf 67626072694811))) (node (node (lf 6346382602072256233604) (lf 1056895) (lf 693635711173345300) (lf 6346382602072256233604)) (node (lf 59927477723149) (lf 1117012567442522202) (lf 59927477723149) (lf 59927477723149)) (node (lf 47834058006599) (lf 9372026940224896368670) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 1098959680723755028) (lf 14966972575) (lf 14966972575))) (node (node (lf 46732801155093) (lf 3522857) (lf 1071941381092065306) (lf 46732801155093)) (node (lf 7583703057) (lf 8043681215233716191248) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 7822347324439237607470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 1157536166049300518) (lf 16846282987) (lf 16846282987))) (node (node (lf 981886983952621706) (lf 3359067) (lf 9002920926362240368678) (lf 981886983952621706)) (node (lf 8120639529) (lf 7822203197156533583896) (lf 8120639529) (lf 8120639529)) (node (lf 64327135158293) (lf 9298140910026889052236) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991998988336) (lf 1157562556744679498) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 110510650499205) (lf 140204578660539) (lf 8781397853597086302220) (lf 110510650499205)) (node (lf 26940786647049) (lf 927848736091652124) (lf 26940786647049) (lf 26940786647049)) (node (lf 516145) (lf 8855211861385427648542) (lf 516145) (lf 516145)) (node (lf 138003407855771) (lf 1157555955514064908) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 96216999387275) (lf 3547567) (lf 8781397857995132813332) (lf 96216999387275)) (node (lf 103915460010125) (lf 7822104113566684741648) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 8855220876281263800364) (lf 13490495625) (lf 13490495625)) (node (lf 1826977) (lf 1157532866709061658) (lf 1826977) (lf 1826977))) (node (node (lf 954862087519248516) (lf 3424565) (lf 9002758795676143108132) (lf 954862087519248516)) (node (lf 1523894) (lf 9372062961325334003728) (lf 1523894) (lf 1523894)) (node (lf 100949364644900102929465358) (lf 9298113875234985246772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 141298653249578) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 121506572230797) (lf 3309933) (lf 9224471006431507546150) (lf 121506572230797)) (node (lf 67624059232283) (lf 8043699234030272217112) (lf 67624059232283) (lf 67624059232283)) (node (lf 134704738771093) (lf 9372026969911710318676) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 1157562559026380908) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13624254603) (lf 114852675792889672121417788) (lf 666610814874189838) (lf 13624254603)) (node (lf 12416524453) (lf 954870334661230632) (lf 12416524453) (lf 12416524453)) (node (lf 1548465) (lf 8043600158137004769310) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 909805195020738574) (lf 6241755165) (lf 6241755165))) (node (node (lf 26939175854093) (lf 3457297) (lf 9076707892761608142868) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 8855139796094808195088) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8634058124478226456770) (lf 8855355984270085161004) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2007269) (lf 1157560354500165658) (lf 2007269) (lf 2007269))) (node (node (lf 10268876937) (lf 3547567) (lf 1125990074983956516) (lf 10268876937)) (node (lf 134702591025317) (lf 9297861658262689251352) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465225) (lf 8043681238323460374586) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368015970476) (lf 945863679390810145) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10551960982613844549658) (lf 3342709) (lf 9076707904856236048426) (lf 10551960982613844549658)) (node (lf 138001528610987) (lf 7600770212876601507868) (lf 138001528610987) (lf 138001528610987)) (node (lf 14967038163) (lf 88521021857818) (lf 14967038163) (lf 14967038163)) (node (lf 1135043461982617780) (lf 6272559592575707807752) (lf 1135043461982617780) (lf 1135043461982617780)))) (node (node (node (lf 86321394720907) (lf 69827243663423) (lf 9224119712466432475150) (lf 86321394720907)) (node (lf 129205167038635) (lf 1135017070347386952) (lf 129205167038635) (lf 129205167038635)) (node (lf 178125984563269) (lf 9298059819944828796958) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087583) (lf 747678910661312532) (lf 6376087583) (lf 6376087583))) (node (node (lf 114910844559497) (lf 3408159) (lf 8707610884998695272474) (lf 114910844559497)) (node (lf 131404458745999) (lf 9371657637358869921808) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114897932) (lf 8855419034664868462636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16711983273) (lf 1157555957124677668) (lf 16711983273) (lf 16711983273))) (node (node (lf 50031738740763) (lf 3260747) (lf 7748515307749944885286) (lf 50031738740763)) (node (lf 12819292327) (lf 9371657641756916432920) (lf 12819292327) (lf 12819292327)) (node (lf 14027399313) (lf 9371927876426256826426) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735727) (lf 130852689133638) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1319071) (lf 3375485) (lf 1107996566926999622) (lf 1319071)) (node (lf 12685107381) (lf 8043564128240474112028) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 1157536164036034568) (lf 14564384921) (lf 14564384921)) (node (lf 139654621749462) (lf 9224119709167897591816) (lf 139654621749462) (lf 139654621749462))))) (node (node (node (node (lf 13221798021) (lf 69827377979451) (lf 6051225687487578062860) (lf 13221798021)) (node (lf 1026919682631049348) (lf 878288798956634136) (lf 9076870070726705397868) (lf 1026919682631049348)) (node (lf 12819325111) (lf 9372026939125384740892) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 1157518572118163468) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 7527046286980775231620) (lf 2105599) (lf 8781343814799604269076) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 1144046259834699888) (lf 97318390292645) (lf 97318390292645)) (node (lf 1468220762757857351) (lf 7822239234749645635624) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778273) (lf 738675003700289562) (lf 778273) (lf 778273))) (node (node (lf 117108525703317) (lf 3260715) (lf 7748542322750639390746) (lf 117108525703317)) (node (lf 16174686383) (lf 8043699229632225706000) (lf 16174686383) (lf 16174686383)) (node (lf 8707854107422429315212) (lf 9371873826633658515502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 1062940778772611105) (lf 16846250155) (lf 16846250155))) (node (node (lf 51129237069845) (lf 3342687) (lf 8781596026274342125606) (lf 51129237069845)) (node (lf 12416639145) (lf 7379535382582227583000) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400632852) (lf 9372026965513663807564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 1098993765584617505) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 92919001391241) (lf 1144052860663316666) (lf 765688907164893196) (lf 92919001391241)) (node (lf 10920724719606218145800) (lf 1135014318951071772) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 499745) (lf 7379481342685233922078) (lf 499745) (lf 499745)) (node (lf 9224371956933029675162) (lf 725160913396727822) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 113811198713999) (lf 3326217) (lf 765693305211404308) (lf 113811198713999)) (node (lf 6936768500368374268044) (lf 9297843639466133225488) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 9297969755648862617644) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 141297579507738) (lf 1810593) (lf 1810593))) (node (node (lf 14429905055) (lf 3309881) (lf 765702101304426532) (lf 14429905055)) (node (lf 11363716799950966136852) (lf 6346382606463792283672) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 131405666967695) (lf 9372080995515052818484) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 1062942981353209898) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 121508719730829) (lf 3342703) (lf 8781532978078582079530) (lf 121508719730829)) (node (lf 67623924883483) (lf 7896161310237346398232) (lf 67623924883483) (lf 67623924883483)) (node (lf 8117540287063797563540) (lf 9372026971011221946454) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1675407238955171892) (lf 1157562559160598638) (lf 1675407238955171892) (lf 1675407238955171892)))) (node (node (node (lf 11476885643) (lf 139105067245757) (lf 693632412638461966) (lf 11476885643)) (node (lf 6789194545579406164104) (lf 954870335063883822) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1515681) (lf 7527109338470707314718) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 1071934784021995534) (lf 16980353243) (lf 16980353243))) (node (node (lf 26939175837705) (lf 3408153) (lf 9224317874148572020756) (lf 26939175837705)) (node (lf 131403519221931) (lf 6346391609265000529936) (lf 131403519221931) (lf 131403519221931)) (node (lf 8634058124478159274122) (lf 7822347323339725979692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676933) (lf 765702099425329185) (lf 15906676933) (lf 15906676933))) (node (node (lf 101715094446217) (lf 3260741) (lf 9076870031144286797860) (lf 101715094446217)) (node (lf 134702322458773) (lf 6420178589958019465240) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448785) (lf 9371864826031473524794) (lf 5436448785) (lf 5436448785)) (node (lf 8523751535) (lf 1098986069003108385) (lf 8523751535) (lf 8523751535))) (node (node (lf 12819095707) (lf 3424633) (lf 9224480015829785559082) (lf 12819095707)) (node (lf 16845856923) (lf 8855148809891132719132) (lf 16845856923) (lf 16845856923)) (node (lf 1777753) (lf 137449759055994) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 9224038644374604775432) (lf 2023543) (lf 2023543)))) (node (node (node (lf 112710479093899) (lf 115457138711701987074490430) (lf 882783596988366862) (lf 112710479093899)) (node (lf 129204361715851) (lf 1144026468625399884) (lf 129204361715851) (lf 129204361715851)) (node (lf 125907840344261) (lf 9371864810638310735902) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604047) (lf 1157518572655034388) (lf 8523604047) (lf 8523604047))) (node (node (lf 7674638256168252833928) (lf 3178789) (lf 9224119719063502241818) (lf 7674638256168252833928)) (node (lf 8781505959783715651726) (lf 9297933711458680799248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793849541) (lf 9372026947921477763116) (lf 121509793849541) (lf 121509793849541)) (node (lf 16174882985) (lf 1157562554194542628) (lf 16174882985) (lf 16174882985))) (node (node (lf 120407194837147) (lf 3457357) (lf 9076680881059448520742) (lf 120407194837147)) (node (lf 16577388711) (lf 6862963498122637312024) (lf 16577388711) (lf 16577388711)) (node (lf 6107603027) (lf 8855355999663247949896) (lf 6107603027) (lf 6107603027)) (node (lf 131407411798191) (lf 141303753916486) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1351717) (lf 3473789) (lf 1098993765584617542) (lf 1351717)) (node (lf 12685058221) (lf 8043618171436002656284) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1157559253780561928) (lf 16711885001) (lf 16711885001)) (node (lf 139654554370230) (lf 9076563770976462258184) (lf 139654554370230) (lf 139654554370230)))))) (node (node (node (node (node (lf 1597579) (lf 13872528070710259286072) (lf 1071931485487415304) (lf 1597579)) (node (lf 99517413531813) (lf 3441023) (lf 1108015258624950342) (lf 99517413531813)) (node (lf 16980091037) (lf 8043681221830785957916) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978075) (lf 1157503178955145228) (lf 67626206978075) (lf 67626206978075))) (node (node (lf 95118293082253) (lf 140204578693311) (lf 1071934784022298638) (lf 95118293082253)) (node (lf 1053944579064422538) (lf 1135020368882270286) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 125907840311429) (lf 8043735266125826129950) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070927) (lf 141297176854548) (lf 14967070927) (lf 14967070927))) (node (node (lf 1946361877) (lf 3326245) (lf 8781415875692177211418) (lf 1946361877)) (node (lf 3288719401) (lf 7527109330774125920272) (lf 3288719401) (lf 3288719401)) (node (lf 130305886871693) (lf 9371765740242601426990) (lf 130305886871693) (lf 130305886871693)) (node (lf 136354744303784) (lf 882796797234806822) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 120407194820747) (lf 3277139) (lf 1071947978161831974) (lf 120407194820747)) (node (lf 3825655849) (lf 7895981166252251250712) (lf 3825655849) (lf 3825655849)) (node (lf 117661972979906) (lf 9372026963314640552008) (lf 117661972979906) (lf 117661972979906)) (node (lf 1144046262788145326) (lf 1062960569982205985) (lf 1144046262788145326) (lf 1144046262788145326)))) (node (node (node (lf 40134926016521) (lf 1702428837122097210) (lf 7748371178268217606156) (lf 40134926016521)) (node (lf 1324087980348211239) (lf 927848735823216664) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12819292319) (lf 6862963501421172195358) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139035) (lf 88520081850380) (lf 138003542139035) (lf 138003542139035))) (node (node (lf 43433863553039) (lf 3252619) (lf 7748371182666264117268) (lf 43433863553039)) (node (lf 130303739125925) (lf 6346364587667236257808) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 8855355982071061905448) (lf 44535120437257) (lf 44535120437257)) (node (lf 729121) (lf 747682209196195866) (lf 729121) (lf 729121))) (node (node (lf 117108525670533) (lf 3440941) (lf 6272640672762163413028) (lf 117108525670533)) (node (lf 16174686377) (lf 9298086833846011674640) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556295) (lf 9372026949020989390894) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930605) (lf 1107976778603741222) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85837127663781805736280084) (lf 3490145) (lf 9003074048749571244070) (lf 85837127663781805736280084)) (node (lf 16711622837) (lf 8043618169236979400728) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785989) (lf 9371927887421373104206) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175177905) (lf 1071986461069115425) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 900803498022609028) (lf 68727732084845) (lf 1071933684510670860) (lf 900803498022609028)) (node (lf 97318121824393) (lf 918841536971112478) (lf 97318121824393) (lf 97318121824393)) (node (lf 96718788214909369626001440) (lf 8855220868584682405918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 1157515273717448718) (lf 6241869909) (lf 6241869909))) (node (node (lf 783713206245908618) (lf 3293453) (lf 909808493555925012) (lf 783713206245908618)) (node (lf 8707709976289488437388) (lf 6862891436130552741904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410416455883) (lf 8043618180232095678508) (lf 120410416455883) (lf 120410416455883)) (node (lf 1712289) (lf 1062938033081122842) (lf 1712289) (lf 1712289))) (node (node (lf 14362787998) (lf 3350935) (lf 9002893903664964468772) (lf 14362787998)) (node (lf 12685058213) (lf 7526974227183351070744) (lf 12685058213) (lf 12685058213)) (node (lf 1071978771065200842) (lf 9371873831031705026614) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 139104396091565) (lf 1107978974740693025) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 8117414157133615890572) (lf 3482023) (lf 1098971775351963690) (lf 8117414157133615890572)) (node (lf 16845873339) (lf 6198817663272125448220) (lf 16845873339) (lf 16845873339)) (node (lf 1761367) (lf 9372081016405773746266) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 1157562559697469558) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 24740957921293) (lf 9445872513900345131196) (lf 747675608167006222) (lf 24740957921293)) (node (lf 163830319906859) (lf 1080971125167358006) (lf 163830319906859) (lf 163830319906859)) (node (lf 9445588753034933305504) (lf 9150422816960100646942) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 1157562552718147598) (lf 16980353229) (lf 16980353229))) (node (node (lf 97316511015053) (lf 3375389) (lf 7453223280784909303834) (lf 97316511015053)) (node (lf 96218744414351) (lf 7526983229984559317008) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 7896161321232462676012) (lf 42336231399437) (lf 42336231399437)) (node (lf 974959) (lf 141298250596388) (lf 974959) (lf 974959))) (node (node (lf 32437673631771) (lf 3424585) (lf 8707628905994274553894) (lf 32437673631771)) (node (lf 1396180759832100919) (lf 7600770210677578252312) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14027448521) (lf 8043735281518988918842) (lf 14027448521) (lf 14027448521)) (node (lf 62129856700463) (lf 141300800766022) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14966841503) (lf 3162491) (lf 1098986069003124804) (lf 14966841503)) (node (lf 4094124061) (lf 8043537106642709839900) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 725164211529007112) (lf 5973385241) (lf 5973385241)) (node (lf 66528440148023) (lf 6272640657369000624136) (lf 66528440148023) (lf 66528440148023))))) (node (node (node (node (lf 11074084997) (lf 16712130777) (lf 5682263784414951669772) (lf 11074084997)) (node (lf 99517413499013) (lf 878285499884830736) (lf 1126030756914511942) (lf 99517413499013)) (node (lf 4228341791) (lf 9371864809538799108124) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195803) (lf 1157509776025010188) (lf 67626341195803) (lf 67626341195803))) (node (node (lf 112710479093893) (lf 9445881521099197104318) (lf 6125012668180596998164) (lf 112710479093893)) (node (lf 59926403964965) (lf 1135023667417153620) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 9298140884738121613342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 945844442366623764) (lf 17114587351) (lf 17114587351))) (node (node (lf 5704687637) (lf 3424553) (lf 909811792090808346) (lf 5704687637)) (node (lf 7583703085) (lf 9297996761853464100880) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 9371783754641110941742) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 91268122722342) (lf 16846266603) (lf 16846266603))) (node (node (lf 981871590655615114) (lf 3473749) (lf 7748542329347709157414) (lf 981871590655615114)) (node (lf 3825639449) (lf 6862972505321892069400) (lf 3825639449) (lf 3825639449)) (node (lf 48933972369477) (lf 9371873843126332932172) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946225) (lf 1098989367538040865) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1188989886728962057) (lf 139105067163835) (lf 7453232280287582666764) (lf 1188989886728962057)) (node (lf 12215238823) (lf 1135014318682636312) (lf 12215238823) (lf 12215238823)) (node (lf 17114325151) (lf 7822194193255813709854) (lf 17114325151) (lf 17114325151)) (node (lf 122610245001371) (lf 1062926485121409036) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1216014783430656015) (lf 3449251) (lf 7453232284685629177876) (lf 1216014783430656015)) (node (lf 97318390243469) (lf 7379382255796850196496) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 9372080988917983051816) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827033) (lf 1157518573057687578) (lf 1827033) (lf 1827033))) (node (node (lf 954848893111279748) (lf 3457327) (lf 7748380198661611896868) (lf 954848893111279748)) (node (lf 12483739828) (lf 9298140877041540218896) (lf 12483739828) (lf 12483739828)) (node (lf 61029271330887) (lf 8043618184630142189620) (lf 61029271330887) (lf 61029271330887)) (node (lf 1639378441600868396) (lf 882798990016725025) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 103914386186389) (lf 3178861) (lf 9076870032243798425638) (lf 103914386186389)) (node (lf 9150418326558640242840) (lf 8855337958876459368472) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 117112149942421) (lf 9372081009808703979598) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867093) (lf 1157559260491448428) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 9597722763) (lf 68727329366077) (lf 9076743917160580661260) (lf 9597722763)) (node (lf 97318121808009) (lf 1080971123556745246) (lf 97318121808009) (lf 97318121808009)) (node (lf 1564833) (lf 7822230222052832739358) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 78070023462926) (lf 8389369941) (lf 8389369941))) (node (node (lf 927837191354310794) (lf 3375377) (lf 1098959680724058132) (lf 927837191354310794)) (node (lf 61026049810471) (lf 7822122127965194256400) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410282221707) (lf 7600977387255553949740) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925315) (lf 1098966830100152346) (lf 1925315) (lf 1925315))) (node (node (lf 10330573028833030774804) (lf 3473729) (lf 1071946878650204196) (lf 10330573028833030774804)) (node (lf 16443154597) (lf 8043483061248158040088) (lf 16443154597) (lf 16443154597)) (node (lf 1071978771065200782) (lf 9372026953419035902006) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 9298240007368016167116) (lf 107762944622660) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 52231030431771) (lf 3228021) (lf 8707773023381373927466) (lf 52231030431771)) (node (lf 12819325083) (lf 6862900449926877265948) (lf 12819325083) (lf 12819325083)) (node (lf 14564384979) (lf 141296371245064) (lf 14564384979) (lf 14564384979)) (node (lf 134705544077493) (lf 6124958618387998687240) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1206988891270283277) (lf 2089087) (lf 8781397854696597929998) (lf 1206988891270283277)) (node (lf 96218878664843) (lf 981891933633462330) (lf 96218878664843) (lf 96218878664843)) (node (lf 1613893) (lf 8043681222930297585694) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 1157515274120101908) (lf 6376087639) (lf 6376087639))) (node (node (lf 97316510998665) (lf 3490077) (lf 747682205236772890) (lf 97316510998665)) (node (lf 131403384971407) (lf 8043492064049366286352) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 8855401020266358947884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974887) (lf 1062939679260966945) (lf 974887) (lf 974887))) (node (node (lf 50031738724379) (lf 3162443) (lf 9224137740059081523238) (lf 50031738724379)) (node (lf 1515703) (lf 8855148807692109463576) (lf 1515703) (lf 1515703)) (node (lf 16174948557) (lf 8855419042361449857082) (lf 16174948557) (lf 16174948557)) (node (lf 13503584177088541343790) (lf 129749620408353) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 270365) (lf 3277179) (lf 1062960569982206022) (lf 270365)) (node (lf 4094009373) (lf 9371720694350722990108) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 1157518571849728008) (lf 14564384981) (lf 14564384981)) (node (lf 140204444672183) (lf 8707610875103090622472) (lf 140204444672183) (lf 140204444672183))))) (node (node (node (node (lf 13221601413) (lf 9445854497302812229816) (lf 8707529812508821061644) (lf 13221601413)) (node (lf 1026919682631073957) (lf 981891930814890000) (lf 9076743951245441122378) (lf 1026919682631073957)) (node (lf 4228243487) (lf 9150566931048665137180) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 747686058225090572) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 7526974222789667537028) (lf 1056893) (lf 7453178241490100633620) (lf 7526974222789667537028)) (node (lf 90673421238059478307651620) (lf 1135026965952036954) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302198343) (lf 9298275992726942973982) (lf 5302198343) (lf 5302198343)) (node (lf 17114587295) (lf 1157559254585868308) (lf 17114587295) (lf 17114587295))) (node (node (lf 46732801187861) (lf 3162411) (lf 1098962979258941466) (lf 46732801187861)) (node (lf 11879702701) (lf 9150485859658302554128) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 8043708253324154880046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 945847186716147745) (lf 16040943819) (lf 16040943819))) (node (node (lf 1286173) (lf 3391835) (lf 9076707902657212792870) (lf 1286173)) (node (lf 8120639513) (lf 6862999526919656341528) (lf 8120639513) (lf 8120639513)) (node (lf 64327672045637) (lf 9371927886321861476428) (lf 64327672045637) (lf 64327672045637)) (node (lf 13577380161132323012656) (lf 1062964968028782625) (lf 13577380161132323012656) (lf 13577380161132323012656)))) (node (node (node (lf 92919001325701) (lf 138004481663163) (lf 9002758782482003574796) (lf 92919001325701)) (node (lf 31338833158153) (lf 954870333855924252) (lf 31338833158153) (lf 31338833158153)) (node (lf 516129) (lf 9297933719155262193694) (lf 516129) (lf 516129)) (node (lf 138003407790235) (lf 1098955282677243916) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 113809185431691) (lf 3383707) (lf 9002758786880050085908) (lf 113809185431691)) (node (lf 130304812884133) (lf 7895891089861657165840) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399305) (lf 9371729710346070769708) (lf 14027399305) (lf 14027399305)) (node (lf 1810649) (lf 84667093229594) (lf 1810649) (lf 1810649))) (node (node (lf 12282224793) (lf 3359031) (lf 9076545771971115532324) (lf 12282224793)) (node (lf 1482805) (lf 9372080975723843518480) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929432590) (lf 9371900851529957670964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 1157536166317735978) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 121508719730843) (lf 3342701) (lf 9224480013630762303526) (lf 121508719730843)) (node (lf 34638576050203) (lf 8855355973274968883224) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510330671253) (lf 9372081013107238862932) (lf 121510330671253) (lf 121510330671253)) (node (lf 1675407239156768852) (lf 1157559260625666158) (lf 1675407239156768852) (lf 1675407239156768852)))) (node (node (node (lf 10403045515) (lf 114852675792886373586534460) (lf 7748299121773691174926) (lf 10403045515)) (node (lf 11342749833) (lf 1080971124227833896) (lf 11342749833) (lf 11342749833)) (node (lf 1548449) (lf 9297978755151535980574) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 1157536164438687758) (lf 8389369885) (lf 8389369885))) (node (node (lf 44531361898509) (lf 3490065) (lf 8707809040083765051412) (lf 44531361898509)) (node (lf 91277957943850287122137102) (lf 9297861653864642740240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8043708269824413548682) (lf 9150503889449974857772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876165) (lf 1125988427864424474) (lf 1876165) (lf 1876165))) (node (node (lf 14563877013) (lf 3178821) (lf 7748542328248197529636) (lf 14563877013)) (node (lf 134702591025301) (lf 9371648634557661675544) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965263) (lf 8043699252721969889338) (lf 7583965263) (lf 7583965263)) (node (lf 9298226494919463764140) (lf 1062957271447273505) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86441664369572614550798350) (lf 3252619) (lf 9224281857446180896810) (lf 86441664369572614550798350)) (node (lf 138001528610971) (lf 7822131141761518780444) (lf 138001528610971) (lf 138001528610971)) (node (lf 16577650899) (lf 141303082745889) (lf 16577650899) (lf 16577650899)) (node (lf 1117027413064843444) (lf 666607516339306504) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 95117487743115) (lf 69826975227999) (lf 7231889366900686536718) (lf 95117487743115)) (node (lf 129204227498123) (lf 927853686511222860) (lf 129204227498123) (lf 129204227498123)) (node (lf 178126521434181) (lf 8043699237328807100446) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054863) (lf 1157516373631746068) (lf 6376054863) (lf 6376054863))) (node (node (lf 7674566190327676371080) (lf 3440927) (lf 8781397861293667696666) (lf 7674566190327676371080)) (node (lf 7010555477762724118670) (lf 6862963493724590800912) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082885) (lf 9298140892434703007788) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369576617) (lf 1157559255659610148) (lf 15369576617) (lf 15369576617))) (node (node (lf 6107389979) (lf 3293515) (lf 8707745999584586399782) (lf 6107389979)) (node (lf 1564855) (lf 6862945483724127797272) (lf 1564855) (lf 1564855)) (node (lf 16174948497) (lf 9298239979323086733370) (lf 16174948497) (lf 16174948497)) (node (lf 132507191861423) (lf 141303216980038) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1319069) (lf 3391869) (lf 1126010965704917062) (lf 1319069)) (node (lf 12685107373) (lf 9371765730346996776988) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1157554855733985288) (lf 14564368585) (lf 14564368585)) (node (lf 139654621749430) (lf 765686708141637640) (lf 139654621749430) (lf 139654621749430))))) (node (node (node (node (lf 7231862348606289805445) (lf 68727731871803) (lf 6125012663782550487052) (lf 7231862348606289805445)) (node (lf 1368103) (lf 878296495538143256) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 9372080982320913285148) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 882782497342234636) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 7527046286980976582788) (lf 2105597) (lf 9076491719979493965844) (lf 7527046286980976582788)) (node (lf 97318390292621) (lf 1144052856904466556) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 9371765736944066543656) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 738678859909857306) (lf 761945) (lf 761945))) (node (node (lf 99516071190661) (lf 3309867) (lf 8707773014585280905242) (lf 99516071190661)) (node (lf 11879686313) (lf 8855355968876922372112) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898083468) (lf 8855419035764380090414) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 1157554857747251238) (lf 15772246187) (lf 15772246187))) (node (node (lf 33537051025421) (lf 3375457) (lf 9002956955159259398182) (lf 33537051025421)) (node (lf 12416639129) (lf 7527109335172172431384) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400518164) (lf 9298276018015710412876) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194321) (lf 1157559258746617938) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 110511187435657) (lf 9372081034554964132026) (lf 882782497476739084) (lf 110511187435657)) (node (lf 10920724719606218129416) (lf 878296495940796446) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 466993) (lf 7527055295275178770462) (lf 466993) (lf 466993)) (node (lf 9224371956933029609626) (lf 1157506477624295438) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 96217938911371) (lf 3178765) (lf 7453250299084138692628) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 5829873768000938803216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 50033081294923) (lf 9371765739143089799212) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777873) (lf 909815645750247450) (lf 1777873) (lf 1777873))) (node (node (lf 12215107736) (lf 3359035) (lf 7453250307880231714852) (lf 12215107736)) (node (lf 93091568025198314593222676) (lf 6420169582758764707864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131406606491851) (lf 8043618185729653817398) (lf 131406606491851) (lf 131406606491851)) (node (lf 130307900154029) (lf 1157554858015686698) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6936696433977169445004) (lf 3375473) (lf 909820588183830570) (lf 6936696433977169445004)) (node (lf 11585104751533025091610) (lf 9298140881439586730008) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9003002018649834406036) (lf 9372081014206750490710) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028053) (lf 1157560360539963508) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 13624369291) (lf 139105067180253) (lf 6125057700878335901710) (lf 13624369291)) (node (lf 1400875) (lf 981891932828155950) (lf 1400875) (lf 1400875)) (node (lf 2105529) (lf 7600896314765679738910) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 1157555955648282638) (lf 14832853149) (lf 14832853149))) (node (node (lf 82209907429036952849072140) (lf 3424537) (lf 9076870022348193775636) (lf 82209907429036952849072140)) (node (lf 97318524477583) (lf 6420178585559972954128) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 8043708252224643252268) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 1157518573728776228) (lf 15906676901) (lf 15906676901))) (node (node (lf 119309428007049) (lf 3293509) (lf 7231889380094826070054) (lf 119309428007049)) (node (lf 9002857885867424645268) (lf 6641539518842936737816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965257) (lf 7822347331036307374138) (lf 7583965257) (lf 7583965257)) (node (lf 7584211023) (lf 1157559257807093828) (lf 7584211023) (lf 7584211023))) (node (node (lf 14966579355) (lf 3449251) (lf 909834881834991684) (lf 14966579355)) (node (lf 138001260044443) (lf 9150296715071022415900) (lf 138001260044443) (lf 138001260044443)) (node (lf 8120901719) (lf 725156514947497992) (lf 8120901719) (lf 8120901719)) (node (lf 8523817079) (lf 6125012661583527231496) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 112711552835723) (lf 140204578889967) (lf 8781532962685419290638) (lf 112711552835723)) (node (lf 837765199746654346) (lf 954876383787122766) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 112713432342661) (lf 8043708244528061857822) (lf 112713432342661) (lf 112713432342661)) (node (lf 6375989279) (lf 882786895388745748) (lf 6375989279) (lf 6375989279))) (node (node (lf 221205) (lf 3195173) (lf 765696603746287642) (lf 221205)) (node (lf 8781505959783715618958) (lf 9371720687753653223440) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 9298276000423524368428) (lf 130305886871749) (lf 130305886871749)) (node (lf 16711753897) (lf 765703198936973345) (lf 16711753897) (lf 16711753897))) (node (node (lf 102814874558603) (lf 3490125) (lf 9224254833649393369126) (lf 102814874558603)) (node (lf 2023607) (lf 7379472332187444281368) (lf 2023607) (lf 2023607)) (node (lf 6107619411) (lf 9298077857433082495048) (lf 6107619411) (lf 6107619411)) (node (lf 140203773255855) (lf 137447141326881) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 29140078370853) (lf 3506557) (lf 1108000964973576262) (lf 29140078370853)) (node (lf 12685058205) (lf 8855274910680699322396) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 1107974028146950152) (lf 14564270233) (lf 14564270233)) (node (lf 2039929) (lf 882780298453483528) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 13020250244) (lf 13872528070710125068344) (lf 1098953083654291464) (lf 13020250244)) (node (lf 95119098552453) (lf 3473791) (lf 1126029657402867782) (lf 95119098552453)) (node (lf 1564735) (lf 7600977378459460927516) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 725160913262510092) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 112710479126669) (lf 140204310388959) (lf 1098956382189174798) (lf 112710479126669)) (node (lf 1417261) (lf 1144027568137027662) (lf 1417261) (lf 1417261)) (node (lf 125908377182341) (lf 8043744273325080887326) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114587355) (lf 909808493555621908) (lf 17114587355) (lf 17114587355))) (node (node (lf 5704458261) (lf 3211559) (lf 9002776804577094483994) (lf 5704458261)) (node (lf 3288719377) (lf 7600896307069098344464) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 7600896323561772761134) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355549610152) (lf 1157532867514368038) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 120409073901723) (lf 3293523) (lf 1098969576328708134) (lf 120409073901723)) (node (lf 3825655833) (lf 8043555118842196099096) (lf 3825655833) (lf 3825655833)) (node (lf 119860996235458) (lf 9372081006510169096264) (lf 119860996235458) (lf 119860996235458)) (node (lf 1144045712696787118) (lf 1157554860163170378) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 40134926082057) (lf 1702429936633724986) (lf 6272640659568023879692) (lf 40134926082057)) (node (lf 100617059377319) (lf 954870333587488792) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 7379472335485979164702) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066955) (lf 141296639983628) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 43433863667727) (lf 3318163) (lf 6272640663966070390804) (lf 43433863667727)) (node (lf 103915460059277) (lf 6420151563962208682000) (lf 103915460059277) (lf 103915460059277)) (node (lf 12101460473106039095304) (lf 9298077839840896450600) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 663585) (lf 1157516374034399258) (lf 663585) (lf 663585))) (node (node (lf 117110136348821) (lf 3457325) (lf 7231871364596804927524) (lf 117110136348821)) (node (lf 16174686353) (lf 8043735258429244735504) (lf 16174686353) (lf 16174686353)) (node (lf 43435743043599) (lf 9372062977818008420398) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722466349) (lf 1157560355305472038) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 85837127663781805736280076) (lf 3514795) (lf 9076861025044543668262) (lf 85837127663781805736280076)) (node (lf 12416524441) (lf 7600959361861928157208) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206611) (lf 9298239990318203011150) (lf 134705007206611) (lf 134705007206611)) (node (lf 16174948529) (lf 1157555961956515948) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 900812294115631236) (lf 68727732084829) (lf 1098955282677547020) (lf 900812294115631236)) (node (lf 11879653543) (lf 927848736225869854) (lf 11879653543) (lf 11879653543)) (node (lf 1564861) (lf 9297942726354516951070) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 1157516373229092878) (lf 6241869901) (lf 6241869901))) (node (node (lf 927828394321764490) (lf 3326221) (lf 945837291111759892) (lf 927828394321764490)) (node (lf 1433647) (lf 7379400270195359711248) (lf 1433647) (lf 1433647)) (node (lf 129206509478091) (lf 9297996777246626889772) (lf 129206509478091) (lf 129206509478091)) (node (lf 9445732885817342951584) (lf 1157554856941944858) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1253401) (lf 3375425) (lf 909817289648947236) (lf 1253401)) (node (lf 12685058197) (lf 7600761203478323494936) (lf 12685058197) (lf 12685058197)) (node (lf 999913480378728590) (lf 9371900852629469298742) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057627309) (lf 1157560355573907498) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1302559) (lf 3506545) (lf 1107978974740922410) (lf 1302559)) (node (lf 103916399583387) (lf 6346391615862070296604) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232641470535) (lf 9372063014101892137072) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104664461525) (lf 6124949611188743929864) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 42333143965709) (lf 9445872513900345000124) (lf 7453232281387094294542) (lf 42333143965709)) (node (lf 163831125213227) (lf 1144021519950659638) (lf 163831125213227) (lf 163831125213227)) (node (lf 1614019) (lf 9297996769550045495326) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 725164212334313492) (lf 14832738461) (lf 14832738461))) (node (node (lf 114908697059469) (lf 3391773) (lf 8781388854094412939290) (lf 114908697059469)) (node (lf 131403384971431) (lf 7600770206279531741200) (lf 131403384971431) (lf 131403384971431)) (node (lf 59929625469003) (lf 9150539918246993887276) (lf 59929625469003) (lf 59929625469003)) (node (lf 909383) (lf 909817289648668705) (lf 909383) (lf 909383))) (node (node (lf 50029859676187) (lf 3457353) (lf 8781415882289246978086) (lf 50029859676187)) (node (lf 11437512784544570728486) (lf 7822131139562495524888) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16174948559) (lf 8043744288718243676218) (lf 16174948559) (lf 16174948559)) (node (lf 8523735119) (lf 115459526115398) (lf 8523735119) (lf 8523735119))) (node (node (lf 8191210140627843104910) (lf 3187075) (lf 1107993268392083524) (lf 8191210140627843104910)) (node (lf 8389107771) (lf 7527046286976412385308) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 738678858701897736) (lf 8120901705) (lf 8120901705)) (node (lf 8523800663) (lf 747672309632122888) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 13221568645) (lf 16712130745) (lf 6124985642184786214924) (lf 13221568645)) (node (lf 125906229502117) (lf 878288798419763216) (lf 1108019656671526982) (lf 125906229502117)) (node (lf 8523341883) (lf 8043708243428550230044) (lf 8523341883) (lf 8523341883)) (node (lf 67626072694859) (lf 738667307118895116) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 112711552835717) (lf 9445881518900173848766) (lf 6272586620770541846548) (lf 112711552835717)) (node (lf 59926403964941) (lf 1135024766928781398) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670170696942895236) (lf 9371927861033094037534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 1157554856539291668) (lf 14967038111) (lf 14967038111))) (node (node (lf 29139004497941) (lf 3457321) (lf 945840589646643226) (lf 29139004497941)) (node (lf 3288670225) (lf 9371783738148436525072) (lf 3288670225) (lf 3288670225)) (node (lf 130305886822541) (lf 9298077843139431333934) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 141298384814118) (lf 15906726091) (lf 15906726091))) (node (node (lf 981886983952629915) (lf 3490133) (lf 8707773021182350671910) (lf 981886983952629915)) (node (lf 8120639541) (lf 7379481339386699038744) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 9371900864724097204300) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323242064) (lf 1157559258209747018) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 84122371432581) (lf 139105067032763) (lf 7748380185467472363532) (lf 84122371432581)) (node (lf 1384489) (lf 878288799225069596) (lf 1384489) (lf 1384489)) (node (lf 516157) (lf 7895981169550786134046) (lf 516157) (lf 516157)) (node (lf 138003407855819) (lf 1157554856002420748) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 1216014783430770703) (lf 3482023) (lf 7748380189865518874644) (lf 1216014783430770703)) (node (lf 130304007577765) (lf 7526956208386795044880) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270277) (lf 7527055302971760164908) (lf 14564270277) (lf 14564270277)) (node (lf 1827025) (lf 882790193923629082) (lf 1827025) (lf 1827025))) (node (node (lf 954862087519273109) (lf 3506479) (lf 8707610890496253411364) (lf 954862087519273109)) (node (lf 1491124) (lf 9371927853336512643088) (lf 1491124) (lf 1491124)) (node (lf 61028197523471) (lf 9371864822732938641460) (lf 61028197523471) (lf 61028197523471)) (node (lf 1639371844329504812) (lf 1157532867782803498) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 121506572230805) (lf 3244397) (lf 9224443984833743274022) (lf 121506572230805)) (node (lf 1531963) (lf 9298059816646293913624) (lf 1531963) (lf 1531963)) (node (lf 134704470319253) (lf 9298122900026426048596) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867061) (lf 1157560360003092588) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 10403029131) (lf 114852675792889672658419804) (lf 5682263785514463297550) (lf 10403029131)) (node (lf 11879653541) (lf 1135014319085289502) (lf 11879653541) (lf 11879653541)) (node (lf 2105535) (lf 8043591150937750011934) (lf 2105535) (lf 2105535)) (node (lf 6241820701) (lf 88520216068110) (lf 6241820701) (lf 6241820701))) (node (node (lf 1187857) (lf 3408145) (lf 1107966880113016852) (lf 1187857)) (node (lf 61026049810447) (lf 7895909104260166680592) (lf 61026049810447) (lf 61026049810447)) (node (lf 129207314800843) (lf 7896125292435443646508) (lf 129207314800843) (lf 129207314800843)) (node (lf 15705342146) (lf 1157559254988521498) (lf 15705342146) (lf 15705342146))) (node (node (lf 10330573028833030774792) (lf 3506497) (lf 1098968476817080356) (lf 10330573028833030774792)) (node (lf 16443154581) (lf 8855139800492854706200) (lf 16443154581) (lf 16443154581)) (node (lf 1071978770998050958) (lf 9372062982216054931510) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298240007368016167084) (lf 141300398080068) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10551816850933027127310) (lf 3277173) (lf 8781559999676346351658) (lf 10551816850933027127310)) (node (lf 16845889723) (lf 7379409283991684235292) (lf 16845889723) (lf 16845889723)) (node (lf 16577667287) (lf 88520082333708) (lf 16577667287) (lf 16577667287)) (node (lf 1135043461982748884) (lf 639585918575034376) (lf 1135043461982748884) (lf 1135043461982748884)))) (node (node (node (lf 1207006484530069517) (lf 69827243729007) (lf 9002758783581515202574) (lf 1207006484530069517)) (node (lf 129204361732267) (lf 1144021520219095098) (lf 129204361732267) (lf 129204361732267)) (node (lf 46734412161093) (lf 8855337962174994251806) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 747678904554364948) (lf 6376087631) (lf 6376087631))) (node (node (lf 114908697043081) (lf 3522845) (lf 7453232287984164061210) (lf 114908697043081)) (node (lf 131404458746023) (lf 8855148803294062952464) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 9298122878036193493036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 581671) (lf 1157554857613033508) (lf 581671) (lf 581671))) (node (node (lf 3959676955) (lf 3195211) (lf 882796791127900198) (lf 3959676955)) (node (lf 16577405111) (lf 9150296712871999160344) (lf 16577405111) (lf 16577405111)) (node (lf 14027432081) (lf 9150566947541339553850) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735787) (lf 141303082745926) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 270361) (lf 3309947) (lf 1071967769371164742) (lf 270361)) (node (lf 8389107757) (lf 6715398554930970476572) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 74771488579592) (lf 14564384969) (lf 14564384969)) (node (lf 136905775308983) (lf 9002758780282980319240) (lf 136905775308983) (lf 136905775308983))))) (node (node (node (node (lf 11074183301) (lf 2056315) (lf 8781316788803793485836) (lf 11074183301)) (node (lf 1026915284316102788) (lf 1135014318145765392) (lf 9076861049233799479378) (lf 1026915284316102788)) (node (lf 8523341871) (lf 9298140883638609985564) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961290) (lf 1157516373094875148) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 7527046280383705464964) (lf 1056889) (lf 7748326146669990330388) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 1144034165206794330) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839069255) (lf 9372080983420424912926) (lf 5839069255) (lf 5839069255)) (node (lf 778333) (lf 1125988427461771284) (lf 778333) (lf 778333))) (node (node (lf 86321931657349) (lf 3195179) (lf 1107970178647900186) (lf 86321931657349)) (node (lf 11879702697) (lf 9298059812248247402512) (lf 11879702697) (lf 11879702697)) (node (lf 8707800064226900869260) (lf 8855364992568851546158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 945847189870624806) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944730714125) (lf 3539291) (lf 9224281855247157641254) (lf 15944730714125)) (node (lf 94300641405253634983526424) (lf 7379508360984463310872) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 64327135043605) (lf 9150666036628746534988) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132188794928) (lf 1157554860700041298) (lf 13577380161132188794928) (lf 13577380161132188794928)))) (node (node (node (lf 110511187370117) (lf 1144052860663447770) (lf 9076545758776975998988) (lf 110511187370117)) (node (lf 89462576903014139050622984) (lf 963877533110681628) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 499769) (lf 9371720695450234617886) (lf 499769) (lf 499769)) (node (lf 9224371956933029675210) (lf 1157559254048997388) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 96217938927759) (lf 3211529) (lf 9076545763175022510100) (lf 96217938927759)) (node (lf 130303739076749) (lf 8043465042451602014224) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270217) (lf 7822230229749414133804) (lf 14564270217) (lf 14564270217)) (node (lf 1810641) (lf 88521021374490) (lf 1810641) (lf 1810641))) (node (node (lf 14429708441) (lf 3424567) (lf 9224119724561060380708) (lf 14429708441)) (node (lf 64325524299813) (lf 5829873772398985314328) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405666967755) (lf 9371927873127721943092) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 945849385739436065) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 103914386137229) (lf 3285391) (lf 882798990151155754) (lf 103914386137229)) (node (lf 67624193450027) (lf 9298077831044803428376) (lf 67624193450027) (lf 67624193450027)) (node (lf 134704470204565) (lf 9298140915524447191126) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675407239156768820) (lf 1157560360137310318) (lf 1675407239156768820) (lf 1675407239156768820)))) (node (node (node (lf 11476787339) (lf 139105067245805) (lf 9224038647673139658766) (lf 11476787339)) (node (lf 11879653513) (lf 918841538044854318) (lf 11879653513) (lf 11879653513)) (node (lf 2105533) (lf 9371765731446508404766) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 1062927584633036814) (lf 14832853205) (lf 14832853205))) (node (node (lf 26939175854089) (lf 3522833) (lf 8781596016378737475604) (lf 26939175854089)) (node (lf 97318524510375) (lf 9371648630159615164432) (lf 97318524510375) (lf 97318524510375)) (node (lf 8634004080183119200394) (lf 9298077842039919706156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1876133) (lf 1157562553523453978) (lf 1876133) (lf 1876133))) (node (node (lf 12416393353) (lf 3195205) (lf 9224317882944665042980) (lf 12416393353)) (node (lf 103915996881045) (lf 6198817661073102192664) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465169) (lf 8855355991966666555450) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007367613317292) (lf 1157554859760517188) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551960982613844549646) (lf 3375481) (lf 9003083058147849257002) (lf 10551960982613844549646)) (node (lf 12550758555) (lf 7895918118056491204636) (lf 12550758555) (lf 12550758555)) (node (lf 16577716439) (lf 141303216980001) (lf 16577716439) (lf 16577716439)) (node (lf 1135041811574325428) (lf 7748299118475156291592) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 112709673787531) (lf 115457138711704186634616894) (lf 765690006676520974) (lf 112709673787531)) (node (lf 102816082649227) (lf 954875284275494988) (lf 102816082649227) (lf 102816082649227)) (node (lf 178126521466949) (lf 8855355976573503766558) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604055) (lf 765693303332282388) (lf 8523604055) (lf 8523604055))) (node (node (lf 7674638256168252850316) (lf 3490079) (lf 9002758790178584969242) (lf 7674638256168252850316)) (node (lf 8781505959783715651750) (lf 7527046280379342618640) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323595) (lf 9371927868729675431980) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712081609) (lf 1157560355171254308) (lf 16712081609) (lf 16712081609))) (node (node (lf 87421711769739) (lf 3342667) (lf 8781532975879558823974) (lf 87421711769739)) (node (lf 16577454263) (lf 7379454317788934766616) (lf 16577454263) (lf 16577454263)) (node (lf 1728595) (lf 9372026955618059157562) (lf 1728595) (lf 1728595)) (node (lf 140203773485263) (lf 141303619682374) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1319065) (lf 3416479) (lf 1062964968028782662) (lf 1319065)) (node (lf 12685107357) (lf 7527109337371195686940) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 1071945231127920648) (lf 16711885013) (lf 16711885013)) (node (lf 136356019486902) (lf 7453250292487068925960) (lf 136356019486902) (lf 136356019486902))))) (node (node (node (node (lf 1122313) (lf 69827243499579) (lf 693631313126834188) (lf 1122313)) (node (lf 30239724216359) (lf 878297595049787416) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325087) (lf 7379454321087469649950) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 882794047046451212) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 1171471) (lf 2105593) (lf 9224065672569438814228) (lf 1171471)) (node (lf 130304007577771) (lf 5756068777307456864272) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453701) (lf 7379535391378320605224) (lf 44535120453701) (lf 44535120453701)) (node (lf 761937) (lf 1157515274522755098) (lf 761937) (lf 761937))) (node (node (lf 117108257235077) (lf 3326251) (lf 8781559990880253329434) (lf 117108257235077)) (node (lf 11879686289) (lf 9298077826646756917264) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 9298140893534214635566) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 1157555957258895398) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 51129237069837) (lf 3408225) (lf 9076743931454231822374) (lf 51129237069837)) (node (lf 16711622839) (lf 7600896311467144855576) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530437) (lf 9372062994310682837068) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194289) (lf 1157560358258262098) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 110512261177481) (lf 1135045110511911098) (lf 909804095509413900) (lf 110512261177481)) (node (lf 97318121824421) (lf 878297595452440606) (lf 97318121824421) (lf 97318121824421)) (node (lf 466977) (lf 7600842271570151194654) (lf 466977) (lf 466977)) (node (lf 9224362949183415074970) (lf 725164211931660302) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 113810124955787) (lf 3195149) (lf 7748398204264028389396) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 6346382602065745772560) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 181424653697099) (lf 7379535393577343860780) (lf 181424653697099) (lf 181424653697099)) (node (lf 2105561) (lf 1157536165243994138) (lf 2105561) (lf 2105561))) (node (node (lf 14362591384) (lf 3473723) (lf 9002776810074652622884) (lf 14362591384)) (node (lf 12416622757) (lf 6641530511643681980440) (lf 12416622757) (lf 12416622757)) (node (lf 122609439694991) (lf 9371783759039157452854) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091621) (lf 1157555957527330858) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 8117288054694580748428) (lf 3408241) (lf 945849385739665450) (lf 8117288054694580748428)) (node (lf 94905178124558541550600218) (lf 9371927857734559154200) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9002984002601856041108) (lf 9298239996915272777818) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028021) (lf 1126034055449444385) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 13624500363) (lf 139105067180221) (lf 738668408912248846) (lf 13624500363)) (node (lf 32438747504683) (lf 1080971124630487086) (lf 32438747504683) (lf 32438747504683)) (node (lf 1450145) (lf 7822257243650597011486) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 1157559254183215118) (lf 14832804045) (lf 14832804045))) (node (node (lf 82209907429036952849072136) (lf 3473689) (lf 6125057707475405668378) (lf 82209907429036952849072136)) (node (lf 131403519221927) (lf 6641539514444890226704) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 8855364991469339918380) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547845) (lf 882795691481792545) (lf 16443547845) (lf 16443547845))) (node (node (lf 7969822190145161560200) (lf 3342661) (lf 765703200816054310) (lf 7969822190145161560200)) (node (lf 1499191) (lf 6862900447727854010392) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 8043708259921224646714) (lf 5436416017) (lf 5436416017)) (node (lf 7584210991) (lf 1157560357318737988) (lf 7584210991) (lf 7584210991))) (node (node (lf 122606218076303) (lf 3473785) (lf 945863679390826564) (lf 122606218076303)) (node (lf 9224227824150619963546) (lf 9297870667660967264284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973401625) (lf 1157502079175065608) (lf 5973401625) (lf 5973401625)) (node (lf 69827109511255) (lf 6272586614173472079880) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 86321394720901) (lf 140204578889919) (lf 909805195021041678) (lf 86321394720901)) (node (lf 1053944579064430763) (lf 963883583041880142) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 117111478853765) (lf 8855364983772758523934) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523603999) (lf 882794047583322132) (lf 8523603999) (lf 8523603999))) (node (node (lf 679957) (lf 3227941) (lf 7453250302382673575962) (lf 679957)) (node (lf 8781505959233624260750) (lf 6862999522521609830416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 9372062976718496792620) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549839560) (lf 765703206922960934) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 120407060603019) (lf 3440975) (lf 909818389160575014) (lf 120407060603019)) (node (lf 12819292327) (lf 7527046284777389129752) (lf 12819292327) (lf 12819292327)) (node (lf 1522266157846528083) (lf 9371864833728054919240) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144046262788374734) (lf 141304022384710) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 160531650773029) (lf 3539325) (lf 1126015363751493702) (lf 160531650773029)) (node (lf 16980091061) (lf 9150422815860589019164) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 1125988426656464904) (lf 16711884953) (lf 16711884953)) (node (lf 66528440393785) (lf 909801896486158344) (lf 66528440393785) (lf 66528440393785)))))))
set_option maxRecDepth 524288 in
private def p44376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cf49934d058e1e1c2c38886c91136299c44f889d002234fc3e7933d1f6a48b46824d3f80221c343878711113a226c6a886b90d62115c227812717ea4cec1ef863d1a7e352c0b6881d1dad4cf638687110d92226c44f8d4f113a354422b844f0f5a1ebc6a38d2b02520ccc1ef93292677226c53392f0a66f4cdc00886c9056e0d2c10d53398caa06a299bc6c900c61c8444d889f1a9e22846a6889d1aa2224435f86b9266a07ec15b8cbd0eae0c341f782990a1e249c2e188af1a8e27ec3d6864d10a94cd622e845706ba0cba999c89b113a35440318a6726662fd403c808b000d4cce328889108ae113c0f683f110aa27f445888ed034e0584998c3df06654cbe7de86e51f694ca644d889f1a9e22746a888a10d861ae4230845705761d3c3ab870f0dfe145423c87cf1a8e1eb499352e59e7a38bc1458eee9a0b226c4508d4d0d861ac4230844f0eb20bec2a58d050eca35126ecc89b08ae1ae423181c517ea38dc74a81971d9e226c53386b908c6117422b8dd91d2a07145fa92e5000e4ca41ae932726570f5c195532991361afc231845d24aa00346a3815f02222e62993cf431c6e226c230845726563bd2972ce3711361b0c231846108ae4ca402d805501ee4c9c1158b030482019415d8cbc9bb3058444d88a11a9a22746a88a671bb22244230845702064b945fa865507e2069447688b113fa21543908725197a0b141608017265b016c00352e5913606ac996811725ca2e62996c89d113635445338461089e001c981932900b601540bf8d3f1a9608b440e82fb1f821c4c41e52e59c6e226c361846308c2117422b800b002e37ec07d93271dea2c0c0108c9d04b64b941728f4326570aec1458cbca6533c8c44d8461089e016c02a8f431cbe0bd41658d04a64f397c44d86c308c611846fd80f901a22c0a992c3db06654c8e79e8fa7059a3c72990cf7f0a4a3eea925c6e124954c7e02a8192a63b228444e870b0e994c6e1be87f4a6330f6c0c5531783b20632924c4e524914c5602a8006a6270ce4101531191422274388874ca61f226c34886c6a61b19740bf81c2a617107c0c181e6a6130c74102825a8cdb225c2ee866d0d514bce2b592f2a5b34b640d452e18d62226c97053078aca001c23384b8a60b113c35881e6a60705f400353018daa124297fc04f012d4bf6354887714022672736c1f50cba39b297dc93106794be60fa83f70836119297bc6d704314bd618a82c0a5e711e425c52f1809e001a736c6850d8d388623385650d0a39b497486c7098a17d42484e1f9c3e388423252ef88f2197c28a4e6d8cae19642484e6b9cda39ac23252ed898a151a975c94908894ba62b28546a5cf131428c52e5845a096a971c467091d4b862a3854d0e2a1e0296fc04f01254b7645989a8a5b722b44ed52d98d52239c4fb899ea56b4ad40d052d793ee248a96ac1f50cce02440e152d393ee26224d2c8b1134a1aa2968c3ef12514b3e356854692531944394829909e624a44bec9a712f928065018a00a59b1b5424752cb8e1a1d521b9c3cf06e60cca964cb710f5e2dba963c70d0ea138467098e1108c94b1618e83fb040a0aea77ccef91df61192961c1a9067a23a4960c9dd12654afe38d86cea57b1b4436752bb87f60c7423252b98dba1b8c28952b78e1a1b3a95ac8ed088a22c44a74e719ce239d423252b38cca21aa77fceff1e02119294ec46725394ac61a5812a9cf739e473d8464a48b12fc9228266919323244f4896e93df26644f752af8e2e1b3a956c4690e3a136a955c87d0ff54aa638d92a8927b280c49e52a987b20a1243dc7130d9d19ee449867b10f54a9e449887aa54b27dc47352a391321e54950c445138627144a6529f912a2264396528fa51e25b294ec5ad0b0d4a6e4fb89be93d727544f5529980a20a8c04952978dc21b3a94ac915135b279c4d65293a48a1302948c915251f228c4d68730a51b228c4d6872aa5170d6c10d52899142227444d8dad0ec6369a943c2cd05a23922942c6c30d72001c00780090a3949062308457003600541624919843a228444e889b08c2113c9208713106e20e430083af07b21dfc3c0851f058e0bd42a089190dde3cca48cc269123a229c4ba84c30dde3d92452c8a512314a0e1658268a4b7013492d48a99152247a940c8a912bd49fe261927da48a09a293dc9e9119149e636186b10c5e151a93bc017000d25c64ea8970a4eb3b2c0808f98a4e722a4482525f9142227492f527188d2005427f8490a4df228444e846108ae014c00a84ff0e9a0af404d526d851a49ae1019269a4a624524c1c9551305499e2c78476a4cb04a400349879332261a931c0691c5d26164db8984a4c30b34132525f89fa1d3292ecfbd0b1e3d7a92dc015000d48d644f889b246949660898e94a4af005c09952558d7e1ae400b801b0b85494e4f388fa917b279c45e5251803216b4099524f81c6493602680c8a497227c44e834d0fa149262609247a46e11ca922c91d248726644ba52418dd2489a91fc96112dd48f6271923b898248e623b923792da25564f38954a46b17543f95233852213a4918c19700e148be1468ef2a45b0134003522b89c611da4b0c9e912c1246648c8266a453275448c52278dde3dd2912c28f09d23342911c7270e5236fa483c9e9120d4886450889b05ce1e0290fc3831e3148762ae83110f29) (q (ReplayFast.packedGroup 6 0x1c947d687af1a5604842e1835d02be1b54007935384aa085a9a3c8a1113e1f649a34d4780c6226c4508d4d113e353c3ec8d410bce15744488395100e276c4568c5703de23445fa808516060c4c0704c5780c6226c4508d4d113e353c3ec8d410bce22746a88891268a315c3918b030112350a64ec89b113e353c3ec889d1aa2299c6a387ad193a4b3400a801926a2376264ec89d1136354444f8d4f1a8e1eb44508d4d0fb2350439e8a670d861ae464e8d430a26147402993511f5a1c949a98cbca6a3228444f93478da61bfa64ec72308de3d5a3ecc73d1136227c6a788a11a9a22746a88c9d1a861c8c3ec8d470f5a3eb436987cea65f227c44e86df0f9d1f6636187d9003e4cbc23f846d113622846a68c9d1a86156444e8d510e461944533889108c611849a3806309e625e445589bf0f2e0c4c581925b01f14d1e44d8c9d1a861f6400f86c308c6118407d935116054cbe3ec801f265d327639e889b14ce228444f86c30d7e1ae49a38c9d08f2144c28e80530e021b4c9ad85c2993b226c4508d4d113e353c9a38c9d07261f6400f873d113a354453388910d861afc35c846308ba351c3d685e30c9a201c4ec88ab13124d643928cbd26822c0c0108b9902be040c2ce846d26a94d6644e889b1aa2227c6a78d470f5a1cf47d686d326c14d1e9a3873d26b23eb437a935d26c3227c44e87cea6bb1f6400f86bf25e54d6e0088006a6b31cf444d889f1a9e22746a88a670d861afc35c87ab0f5a351c23c85c30a261474008935780a6001a9a3c73d113622846a6889d1aa2299c36186b90e4a32f49a393558a2614740299353811e001a62bc89d113635441f88655114235342b0831303e2227c6a7889108c6201c4ec89db115622b447388d11342069c06e86a902c2072c04f930518ad4d1e44d88a11a9a22746a88725197a4d5c3ec801f113e353c44886bf0d72118c22e845708da11e46a387ad0bc6193440389d9115626242ce810302be2e640889346a6a3226c4508d4d113a3544391873d14ce1ae4231846108ae38bc033806917ea32f40e1932d05814d3e0e1805d000d1f6639e889b113e353c4508d4d113a354453386c30d724d643928723197a350c9ab87d926a6144c28e805300c602240488b0317ea07c4189865507e24d3c46788ab11ce069c0d493510bd62e649429354a6af226c4508d4d113a35443918d430e4a32f439e889f1a9e299c35f846308c2117422b8393072a0e3c9ae8c9d173234ac102815f023a0b1403e80068fb3226c44f8d4f1a8e178c44e8d510f5a22846a693590e46350c3928cbd0e7a22442308457100e276c45688d126ae4d046fd8b030da60c4c3ec934f1a960b129abc89b113e353c6a385e3113a35443d68891100e276c45688d1114235349ac87231a861c9465e873d0d861ae49ab934f096614729a7c06301122c0c0f8934ea6b31cf444d889f1a9e22846a6889d1aa222446fa84b326ae4d644e088ad13b64d749ad8d470f5a4d7e2f18806a6b7226c44f8d4f0e7a37d49ae84b3114235349ab9359138222b44868f6f26b617ac5cc8041193a1bbc11d535d87260e5464e804117314d6e39e8df50966226c4508d4d26ae4d644e088ad13b623746ea889f1a9e22746a888910d7e1ae440387ab0f5e170c695814f02422e629acc73d113622846a688910d861ae435887970f2215642aa85610eb2350c6a28b030a3a038c2a6535786220c4c64e803f16054d5639e889b1142353444e8d5114ce1b0c35f86b908c611740af8df5023e1c943918007197a350c03e851ca6a71cf444d88a11a9a22746a884791a861c8c2598df4a6a3058439e889b113e353c4508d4d113a354444886c30d7e1ae423184570206170c0e087ab17ea201c9a2819713b61c9439188ad197a350c468851d01122c0c189934f8ac2038239ec6d10e794d3646d814ca6970c4c2b08796a6930fac42a534797ea02440e2534587e21954403885513b24d0e4fb89f4a6831b0c2318461011203ea99fc7ad0bc61934403859b25a6276299ed33508ed4cee44f88a10e01228e45188fb040511c6238933592be4cce9398202a653240c940c99912b92416482928108ed1cf639e889b14ce1b3a682c93313ba27e239ed3291a0a1cf4364889f113a1c4438693350f9e1eac44d872111421afc35c87010dfe4cec2dd850f0eae4ccc6a1533b9136299c22b844f0b560ccc1ef804f265e4cde01c8006a65f1b0c35f84b8a6531b2438893291a0b226c44f8d4f113a3544682932f0f561eb499b8d470e1e1b24450889f113a1b0c38086ff040a4bbc3ab532fa65e07ec390889b1142353444e8d511122018c15b8cbd061a0fbc14c8923124e22ac45789bf13f6215434f8796a65f341439e870f0d921c8444d889f1142353444e8d5111221b0c35c846308ae07145fa865507e221544fa88ab137e37643e78d3f25de1d5c6a182050ab23274993c3110f2d341639e86c91136227c6a7889d1aa234ac3e887af266e376239ec6c90e42226c44f8d4f113a354444881031a0a07ec00b93271a56086c3d783eb071e1cf419e8d431266194445689f910a94c9e1a58d049a9708143804d3f913e228437f4d059136227c6a7889d1aa234fc6828d2b0f5e1b243e887f50e164cba69fc70f0e221b24450889f113a1b0c35c846108ae0aec3ab85151a7e16dc3e74d3f8e22) (ReplayFast.packedGroup 6 0x1e5c94d89229243327403181fb113622746d088a11b36248400f803f164207c4189856101c2233c4558923126234bc1028cd90e4a0fbc14c4931913624840208bb9007e2c8444f8d9f113a36843d7934692433274009889b14f6227c6cf889d1b421ae4231845712421ebc3d68d2f1b1e0814493812725e20702493c6c308c6118404e809b009a03e2490cc9d0026018c0fd889f1136367c44e8da10d861afc231846108ba24c459080f9009a2484606809b0caa0fc41028d2f071e249c081810f2681249e0f692c292431b0c230846301f2027c64e801300c607ec106889b113a36844508d9b11221ae422b808519b20c3439283ef1baa3eb414c86e11242249c10d88b5115e0d6c47889fb038221540b0869703a2076463d4931993a004c106889b113a36844508d9b0d72118c22b80cf1262081466c809d012e1c940278fad06b60702498c8a11136366c2b0831303e2327403181fb113e367c44e8da111221afc231845d1a5e0fac1c793471772057c081833d126224cc45588ad119e252447480dd088a4d5499c8c0ca6ab027c44f889d1136118c0d5811b260a1f4c63d81c91d9d4d1e44d8c9d00261ae42318457268e040c0878c0d0382013c44d934d94f6001a9a3c89f1136367c2f5838f113a36841f581f103f60cf449888ab2699488638b92209b1b1b0c2318461007e03ea64ec20d113e226c6cf889d1b4222846cd86b908c6115c64e8d2f268e4d541028d8d19b2303439281c51f5a049c3d68d8ea6ab1b5c99d53479136327469786d7113e228435c846308ae0d6c0e28c0d1b1a1c029a0c15f17714bee4ef88069b1b226c64e8d2f041a22746d088a11b361b0c2318461040a082c12a8cd901f62c0c5904d2b8dae228444f82430e013276106889f1136367c44e8da10f5e32749258fac993b492c22b820d08c2226c4508d9b113a36843928cd90582227c6cf87af1c6e1b5c450889f11361b0c23184610e02095412180fb1bf63c8c59086e901a23ed472f871705da1e02106c20d1a5622744508753113e32741028cbd841e1c02106cd2b041a22744508753113629ec44f8d9f1b421b0c23184611a5e36343d78e37193a0a9436e874d263a0864386870f1f8232f497d824101f637ec59080d1262a397a97dcfb51e86226c230844f05ee3c8c1668d10993b22744508c9d0ea549062398dd9a65207fa6c6c89f113a1b643e84d4f913e226c6cf889d1b42117422b87ab0f5e1eb46978d8f06ba040c0938121181a2ee40f6865507e206a42f5839502a2353647389f711b534ae44f889b1b3e22746d08d4d0f5e34ac6974d4d913a22843a982ab00c61c8444d8d9b11221b0c3588461089e1b443a6931d0e1a1c3c6a68c0d010a2c840f883130ac21e5c4e388b111aa037404f82fb0a9634440528d8c9a9b226c44e8da111221ae43588457089e07b432a83f110aa27f445888ed034e05841ef863d1ab605b46ca4d43915e270a6a0c075000d34ae44d889d1b42227c6cf87ad1b1e11744508753056e115c3d5835d024e30341f887210caa22440f6810300c606a447688b113fa214c155820d14f61b443a6870f25e232f640b889b113a368435c86b108ae113c1ef863d0eaf356c40e8d94841b227445087530e42227c44d8d9f1b42224435f846308ba115c106808b00223034004815f197a2ee469785eb072a4d143d5801306b91d4e3ab86c90ea532f644f889b1b3e0e3c44e8da10f5e1c8444886bf08c61174106808b002230340af93450bd62ee2106c721113e226c6cf889d1b42224435f86b908c6117422b8c9d001a083400b8d2f02be07143d7838f177230342f59344993b118422b82bb0da24c425fac46108ae2fd4106800905892fd6361846308c2115c0038b99040a011c03a80f700ae0b025ccc46108ae0b1402882bc96070654143872500ca02747174a679142227c38080410dfd259e00980068fb325944ee89c08e7b003400347099142227c44e889b11221afc35c8d511a9a353c3ec8d410aba179c64e934717ea2e640f783950e1232f418687250f2e270445688dd12ca1cf40a88d4309511cf639e806311362fd45cc87d91a821b0c2318461003e008c07d8b028e7b226c4508d4d0fb235042ae889f1a9e22746a88709197a1c94448830d0f2e270445688dd137e22ac49193470e7a3eb43d78d2b07de2fd45cc839503de179c22e8457053207ec1ae810302991c2644d9347193a227c6a787d90e7a22746a88a6708c2117422b89670f5e34ac384835d057a0b140948d4780a2001a384c8a1113e083c10287089a8711b408185c298af22cc48949679136227c6a78bf517320e549a388a11a9a1f646a085e70aba1cf444e8d5111221b0c35c8fad100e1c8c4ef8d43115e259c62b84a91a8e11b428e4c5791362fd45cc87d91a82007c011934116052fd664e889b113e353c3ec8d410bce1cf444e8d511122118422b935526b237640818121023634ac5fa83eb071e201c62b89d9058a22ac0fd92fa9bb3226c4508d4d113a35449a3873d26b23eb43918d4326aa327453386bf0d72170c920800700fa37629acd355268e32743ec873d1136227c6a7889d1aa2299c35f86b908c2117422b87af1a5604842e1835d24821b8c0038333091a01f413882c0a6ab4d1c64e889b1142353444f8d4f0e7a22746a886bf0d72118c22e8457197a))) (q (ReplayFast.packedGroup 6 0x151c27f84b89c834e0c450889b1536001c720804d009e014c9c08c1b2712367c9c25389913a226c4508dc9113e371c3d687af1b66048469c4e41a706018c450889b15361ae4358846308c2117422b844f000e0144026804f00a64e049828c1b192639049c48709027236ec33c938b02ce05946e08d770c7a246441a837905ea391c77f8d250f024e361678f1ea717227444d88a11b920fc432a81ed1122115c22781a711ca23b445a88b111e227f40e98851081a205c1ef8d76a713227444d88a11b920fc432a81ed11221ae435884132712069c47288ed116a22c447889fd03a6214433988170c7a37029c4c4131136227c4508dc7071222746e483f10caa224435c86b102ce370431e8817123221441b089f3270f280c49a5385913a226c4508dc907e2195423193051926227c6e388910d721ac47678e5f02ce07246e0863d102e24644288f2313e60de445a8709126a0e241b04e41913622842319305192622746e48a9b113e371c35f86b90d621eac3d687af1b6634e42de8e41028a16241bc83290c7a35dc48c81651d4d390644d88a108c64c1464986c30d6216046e0854702ce36a47208ebf0a4e3aea9c1c6bf08c61174008800902bd4e0644e889b1142372444f8dc70d72118c22b804f00f601e40e0820d0ea6367c67d811b0e5236cc3d68faca6ff1ca47d644cd9142226c36186b908c6118422b8515099a016402e84c91b8203dc0e193051b522cc460d8c930146059c720537d93c24dee4d388e0a6f33c3c79982cd1ee94dde7978f59059a3c1a9bacdfb09463d729b9c059000d4dc6450889b05e21e029b7c70b0efd4db61c187f4a6d70fc40d445519142226c2ac85511b514d263d79348a6d3228444f822f0e0d4d9e44f889d0db21f3a9b2c8a1113e1b4437f534f8d72118c22b934f02594d8e46e89dd134122be45788d2a6c3280c478535d830a001a9acc0b5000d4d5602f8006a69b01e40035347913a226c44f8dcb1b6a178c2ac8dd50206224436186bf1eae11bc6c384b9003e4d3437a8cad06220e4c3cb89c1115a23749a3534d9ede30343778f1ca68f05440a98bc2a6830064248530180324c0299cc1511a9a06a2682c379065d0cee682833aa653013c9824f9782a6050a6a7cf6f1f2e17247d749219142227444d89211a9e3722961c46108ae0b144908d2ea537017c160525980264d5a6e6c89f113a0d3c3e84dbda65211d26cfc34f0da60fba6cdc8a1113a226c6e4892117332e640034d8f8dc208626bfc89f113a046c08c87d29ab7227c44e889b1b961f946de4d4f8e4e3402697c89d113622846e486c308c6118422b80fb058a2cd468080690e4e38ba66cc8a1113a118422b87530db24c4415d49219142226c4904a7b9142227c38349218e461ca467d42999142227c36186bf09721bfa106c921041a226c4508d9b113a368453d872519b22e6414c934c993b23840a64b218f5e496253dc20d12423bbc49180630532226c53d889f113a2c8400f8d4f1f5a1b4c3e887cf066a162c64e822f197a3d5c688c4b3091932f623b8ca9a652080264ec20d164224844918063003e353c7d68c7b8da64cea606c8a1113e092c3804b2192460a64490820d113629ec35c846308ae2c841bc80071732013c026892703824c1409e8119065d2c861068df512423bbc44d846108ba3272491c2991242083444d8a7b113a36844508d9b0d72118c2308457058a336439292e518f62c8458189231819327612d8f1d046232a263dc921041a228444d8d9b113a368422b8461058a336439292e5053229ec3618463177303dc499c057000d0a66490820d113622746d088a11b36227c35c846308c2115c14c8933058a33643928e2f1bea002c0e28c0d00ca2c8401880330e0d24ce14c8921041a227c44d8d9f113a36844508d9b11221afc231845d00c600240088d4f1bea37340af8725177233642f583950102201c59089e30626158407088a79166235a14cc921041a227c44d8d9f113a36844508d9b11221afc231845d08ae007c63d801102be2ee42f5839505322c84040807f19b230343928e8f268a043c3d5835d1a5d0a6644f889b1b3e118c22e801f0d7e31ec008815f17720e542f581ef002a018c4998ca9041a22746d088a11b360c4c2b080231afe1bd414c8cd9011630341f888a71a5e0fbc3d7810f1d29229e22b820d08c2248415e889b14f6227c6cf889108ba0d743d588070d9e276c1378273115a34446ad894b0816111214cc8910e4a0a643cb8f57138211cc456895d13b6229c40389030f5e080263dc01f08ba1184490889b126632a412d8001041a22746d088a11b361b0c35c846308ae0b1407d8cd916421c949728e2f00ca03446068e5903860b9413e8179018924ce00f8921041a226c44e8da11142366c36186bf08c6118422e845712660b1407d8cd916421c940108eef1c5e2ee40fe806502be34bc0918c0c9267227c44d8d9f072608bc00f8921113a36844508d9b11221afc231845d08ae00440af8bb90e0217ac01086d316420d74040807f1a5e336460687af0e4a4d12498c009000d248e99681c292433274009892112461b5c10b49239246248444f88a11979248e4908c9d00264bda490cc9d00c607ec44d889f113a36844508d9b112224846bf855d0532336410486fe87df227c44e87d085330c3439283ef0532) (q (ReplayFast.packedGroup 6 0x248a336c8a111361afc231845d02060444336470991362284361846108c622b407d8b31113a37241f8865503da1afc22e81a91bbe040c011866d82be2f0221ecd2b11362284361846108c622b407d8b3101ae22ac4bc88e7113a37241f8865503da1ae4358843d08da11e410680670ab6069c70b84ef02c2246425d8e390c7a4e2a21ec6d711362284361846108c622b407d8b3101ae22ac4fa88e7113a37241f88655113e371c44886b90e0210f4032806719f6248c102851d1a721c849a4443d83da1afc35c81a90206492c2e140d7913a226c4508dc907e207b4456889f1b8e224436186bf0d72118c23088db13b2035c69c843d178217ac1ca814f029a007c081811101f636cc5988021004632ac6c2866d03f6081467d80650e1234942e14709861611b423c820d0ab624a2336c89108ba115c767443d915a226c44f88a10d86118c230843d166203ec01d803d0e0d10f644d889f1142371c7208dbb0bba035c69c89d9133e23cc44e8dc90caa07b44568891087a1f942188393071232ac384866d026a054c64986790d52075c06c80d51bbd1f964ec889b1142035c69c889f1b8e39046dd85dd087a252444e8dc907e207b44488445119e4e2440187e50e1204d4649840d065235da467c94903da227444d88a11b920fc444889d9113e371c2ee843d088a267c35f846308ba115c0af88cf001a3b3e1ae8d258f56201a467c89b11422a6c003889b113e22846e385dd113a372432a81ed115a224436186b1119e324c33c84150d5234942ad8557124636a406084c90a8d233e450889b0d62118c09a8709081210446bb8d25017a4c2a336c46308ba1afc0af801f1136227c4508dc70bba267c467889d1b9219540f68a9b1122010401a8d850abe1aa433680df0cf2370404f8c9326ba4c1221ec8ad1142226c54d86bf08c6117421e830f06160c1c6558cfb1a4a4b141368ecf02be00d40034ecf9136227c4508dc711224e244034e419136228406b8d3913b2252444e8dc907e207b444f8dc7112204dc09c8c930e120e2420984451c824e24090935f1b65390644d88a101ae34e444f86bf08c611740af8e411d9e2cc401d87069d9f22b4450889b15360c3c1858307195633ec6928035258a09b40034e419142226c01e804116620c3c65540d7929223cc46d889d113622846e483f103da22b444f8dc711221b0c2318461071e31ec5e08e410d3217746dd81370272324c3848413088a075c04f80f71662035c450889b0866034c0eb81371925035e44d88a1113e371c72085e71b0a17746dd869911b631ec5e0838f129223cc44e8dc907e207b44568891026e04e46498709082611140eb830f01ae32ac0208dde9c83226c450889f1b8e0e3c44e8dc90f5e2764448880698f70e3c0f685eb021e0532456c89d113622846e4889f1b8e018c7208bc103de17ac1ca8c7b1a724e7435c846308ae22b499f81c0915b226c45088ad15363b3a99fc89b114222b454d92f09d9f001c44e889b1142372444f8dc718f634e43d7807900f633ec3a9820d1b3e4dfa6cdc89f11364db263dc8ad2726226c44f88a11b8e39045e083951536117422b8d2b1b360d740818007009e014c7678c7b1b653b3e44e889b1142372444f8dc711221ae435887ad267e3b3c7c785770c2218e46e04c7b913e22849c9889b1a56366c22e845706ba31ec0818dc71c822f041ca85eb03de018c44e8dc9024e4e6c60d4d9ba72634ac44d889f1142371c7208bc1072a17ac44e88910f560d3c36988070f9e303437f89d9115625e46cd8479113a226c4508dc9041a194423688ad00c62a6c36186b908c6118422b800724b6014402780f92702070404e84f30e420af26cdd3931a5622b444d889f1142371c7208bc1072a17ac44e8dc91536224436186b908c6115c003804f00a6070460d93450e42366c289820c921f08dc46f89c5121d4ce60f7933898f7227444d88a11b9219543268c1b024e36ca590c89f113a16ac3e7493593ba237245ac6c308c6118405d80f8915b226c44f88a11b8e39045e080130022005459087ab072a17ac4488c7b100e276c456894b13ae22d449a86d307de4e846499393043a4e7c384841306c12c8644e889b1142372444f8dc70d7e1ae422e845716414e86450889b15364ca400380112652226c4508a9b000e00540098e41178222746e4889f1b8e1afc35c845d08ae2c8400480150da60a629cfd3931136227c4508dc71c822f041ca81ef113a37244488329044e35dc69283e70816111418383031662020467d5375a6ea3dda9cecc1b0caa043c9cdd36b1a9a05329ccc94b08894ca6231804d26514e4e450889b15364e6c00388a1113a226c2318461089e0144026804f27320bd49828d2519260284598807700ea08343a989211e7a4e4c78e539b913622847208bc1113a372444f8dc70d7e1ae4230845d08ae004c0088009002a096c38086d31643170c1ae8db3164234e29ccc89d113622846e486b90d62115c2278051009a013c0298e4712320f7c31e8e65272f35dc9cac81d1b814e4e450889b08c2113c04f82cb05ea34929c8c8a111361b0c9708784993b07bc0a880e111ba277446848b183de27844588c9ca71f36cc0938d38a71718546e0498f9162263a9c2c6d70dfd4e0644d88a10d86118423180f916621afc35885570abe156c6d48d85041a) (ReplayFast.packedGroup 6 0x3b5a459c8b311f1252636c874e9157228444e820d0ea6248445548e7a5421e5a46dc16d02ca323a467c3bb04cd22b6450889b0efd22ae44d846108ae38bc160883d907a2b5c0358afc907b019c0348bec81af115c45686b908c6226c45080d7183607146cf8457115a1ae4231889b1142035c60d81c51156002c46d81c3113a372454d80072606248c9868d771f5a370440e8fc10e1a20f2455c8db115a22ac4678e36915722ac456889b1142035c60d84570d72118c0e2889d1536227c47389890fa616dc4a449899136228406b8c1b08ae22b435c8463038a239c6bf88ab15361b0c093934f26ce1462473c89f113a048c09287d2919f226c45086c308c2118c45680fb1662236c35c845701ae306c0e181c50d7e37ec0688e5f00aa233c5e080231b0a239c00c84b891cf226c4508463115a1ae422b80d71836070c02a8a9b000d233e456889b1142035c60d84570d72118c0e28a9b119d22ae44d88a10d86118423188ad01f62cc446d86b908ae035c60d81c3038a2a6c6cf8dfb1c6e034472f88ab00aa32ac0108bc1119f045c00348ab88ae22b435c84631136228406b8c1b038a367c46d8e371156233c6c248db88ae22b435c84631136228406b8c1b038a22746e4889f1b8e1eb43d7938e919f226c45086c308c2118c45680fb16621ae422b80d71836070c0e28a9b1bf6008c0688bc11cbe045c98a48ab91362284361846108c622b407d8b311156115c35c80d7183607146cf81c3113a372454d889f1b8e1c2469c87af1bf638dc0688e5f00aa233c003801705761bd498848cf8d7222b422b84631136228406b8c1b038601540e28a9b08c249dc16248ab841a22b4450889d113633ec3a9892124c51f963a989211c5d1c262308457040a4b1437a9311058919b675f84e91c1915460518e58899b16042dd443d88ae118415d88a1113a08343a9892125c909d622b844f0e3a1c641ef40d7913a226c4508dc907e219540f688ad1536227c6e3889108c2117422b80d71156239c4fa82750aa21c849a4885510a634e43d587ad06ba36cc0818129034a058421e8cfb0576001c40b889d113622846e486b90d62017c1388988887b227444d88a11b9219540f680d71156239c22e82751122227c6e389f50aa21c849a48d3908ae0fc442a87ab06ba040c9b587ad1b6604a421e88ad15361b0c2318461050e019459880f7000e233c24084cc8aa310f413a80d71156239c45688a111362a6c36186b908c2117422b844f058a147428c8cfb0aa21f94708828d1c36017c942866d0e1236cc23c8d848fcb154444d88a1115a115c2308275058a33ec35c86c3087a146454d846300ca0a3c1488b311dba03ec02f92848aa3226c45088ad08ae118413a82c519f61ae4361843d0a322a6c2318e2f25ca019402f8b31250a03ea21ec275115a228444d846108ae083421e82c519f624840358e2e887b083413a80d7115627d4473889d113622846e483f10caa07b44568a9b113e371c44886c308c6118422e84570e4233643a9934910aa0aec69c87ad06ba36cc081812914f64daa13ac0d7115627d44bc889d113622846e483f10caa22b454d889f1b8e224436186bf0d721ac42318461087a003413a87210dba4d2442a88531a721eac3d688171b661f94106874d263a1c3c1a585c308da15146d4855109da13cc25e80671b822cc446d863c931335dc31e93948fcb228444d889d1b92227c6e383f101ae22ac4fa8655112209d439088550f5a36cc3f2843d001a22b454d84791293133400342758fca10f400680d71156262444e889b1142372432a88ad1536227c6e386c30d72118422b82750a3a146423684790dc636cc3d685e30b3a04445e08041250a4a6c10b4275887a083400688ad1142226c44e8dc91536118422b8949177238bc4228921000e38e4160827504e220e25dcc8ad1142226c54d86c308c6118422b806700d62cc467d80f712660b024a4c43d01ae22ac106800d13ea227444d88a11b920fc432a88ad15362244361846308c2115c42a89210582252453dc06717722cc24a4c8ad249638da494c6e3091d248e39086c30d72118422b805b00ba0b0428c89210419236e98a80f6919f227444d88a11b920fc432a88ad11221b0c35c86b108ae113c02b805500b21464390874f10a61c3431e83df272d1f9621e825514f510f606b88ab11ce227444d88a11b9219540f688ad113e371c361846308c203ec59887e50f561ebc69c88cf26d6019467d820514f6226c45080d7115619b421e8db2919f228444d866d1b661b0c2308463115a03ec598897911ce22746e486550d7e1ae422e8103119e057c2e18bc108da11e410680670ab6236c27947e59142226c06b88ab0cda36cc4fa88e7113a37241f886551122214442a87210fca10f446748db9242377c10280211955233e44d88a108c6117435f810302be2f040878d390d86118445680fb1662361453d8709040a019467d47e5902e226c45086c308c2118c45680fb166222746e483f10caa07b435c86b126d6069403381611246147423c8d850fca16dc2d6863b1f3a184c6e047e591362284361846108c622b407d8b310d7e11740af8de300462f02336c89b11421b0c2308463115a03ec59889f51312239c44e8dc907e219540f6889f1b8e224435c87ad0bc62154390866d26d61674033846d0a3a)))) (q (q (ReplayFast.packedGroup 6 0x307403180d70d861184231814f01f22cd42b0831311421ae435885471b5a028c4698e5502c2059c0b28dc51af218f47288525106a1dfc72e44a989fe014c04a4479913a226c2a88c1d00c61b0c2308463029e03e459a889f1b96035c35f86b108ba057c5e1869f11c211b42548d870daa235c0108cad08f238f474280a1014627d46948dad0dde3a442a3877b1cea4884695926e91af053c44d889d0d86118423180f9166a154460e88e10d7e035c44f8dcb00c611740af8bc308da12a46c386d50d3e22846f184790e0112a62f58561062607c401180e10952235c4a9896a91c3226c44e846308ba1afc0af8bc307de1b0c35c84b90b86361c6da80230222378a34fc3ef113a226c36186bf002a004c25c8cd926ea361a2a8c3ef113a226c54e86bf0d72238464b8551000e0054008869e91c30fbc44e889b153a118c35f86b90d62113c0f3932925e24d6c00a869f811a022c2e189211a01154644d889d0d861184231814f01f22cd406b88a10d62014c03c807b0a8e34043a98da11b5a1c9c2a8447982060fbc44e889b08ba115c60e8111021e36d469d847906ba081404e439388c61ae422b81c31246001a188c3ef113a226c23186b908ba115c08181c506ba30740878d3a829f227444d889f1b96053c67d814f062212cc34f889b113a2c8459a81f1003e0e4c4d388d501be038469289c912a6244c4e189c513be238444f8dcb112234e4656804104aa2f0c2f58151100e040c66c4d2580c6035c44e889b11221b0c35c87950f2e27d43908d251e9d34e611780631142227c44e889b0d861ae42308457047a07ec38086d10a3a0b146d080691a010e4e44d889d16422cd40a784b30d3e0c4400f889f1b96035c4488911138e1e543ac88e3043a092c656839304752c860a784b3003e227444d889f1b962a7423186c308c200cc07b803f007a32b45e18393164234e44908d411a01248644d889d1b420fbc06b88a1050e1c9c3a98fad1eae4d1c4908e8e9a73226c44e8b211b42227c6e585eb00c60fbc54e86bf0d72170c081800700e601d460e8d010ca60fb499c4b21913a226c54e8d3895fb044432793388d3f007c1f7889d1136227c6e580d708c61b0c35f86b908c21a8c34f85610ab22cd46d080f7007e00f4044808700c632b45e18d01183a0e4c1f6933902222c82188c0d7113a226c1888313195a00fc59a49f5913a226c36186b10eb214bc2a68dac92430fbc44e889b0d7e1ae4236859715f9053e44d889d029e2f0c0a9889f1b96361c2f380d70aba0fbc450889108ba115c383824b04aa00ec1ae8b351a760c4c1c788e30eb21e5437f89c30daa271466c92fa91c71b0c3588461089e27d20a7c89d1136227c6e58d870bce035c2ae801f153a2284448814703de0e540a788e111c6269c4a989e112d6201c254846d0e0e092c12a892119b30fbc44e889b113e372c35f86b908ba115c1ae85c3195734ec3d88db49243002c0228921000d31ee7d68eef06723a3a490c6c308c2118c07b88a1113a226c358844f00ee01d402980511b424d942a382f5124234a43c2932297eb1c849a54b999c8a227444d8a9d000e2e646808e5905220a3470280511c912c860818afd8b8636d24fac54d05fa25e644e889b1b5a035c6948765113a226c6d688a11a521e140528e5c8e13271c305c9a711a9181e189856101b913be0f7814e87df367c3d5889d1136227c6e5889108c61ae422b84ef003e0fbc0e28c1d03da181c5e183950bd632aa303c4ef0da6299a1f7c4ef26a20fbc3698c0d003e227444d889f1b962a7406b889108c2113c0318607178600f40208b35195a07c418985610726038446a8007134e01440268911138e0bd411d8795250e34a2303c89d1136227c6e585eb072a13bc00f81ef0f5633621f7c4ef003e1b4c6cf87ab113a226c44f8dcb153a035c450889108c61ae422b800907de071460e81ed0c0e361c383855d0bce00d40188bc3166a0e54189880713b6277446889c101c24d2c032872117ea3402303c89d1136115c6cf86b908c600240e28c1d03da003400f87ab113e372c06b889108c200dc0198bc3166a0e542f583130ac2201c4ed89dd11a22704070934b00ca1c841628d0089df1b0c35f93510972227444d889f1b96118c22e8d9f0d7e057c5e185eb072a1eac448880713c2269c47081ef029e4d444ed89dd134227644fb89790d861ae4230845708da2c846bb89f508f2368427781c501f6307459a8c7b0042019c69d8cad0e121f92277c0d70ab2227444d8a9d1122118c35c86b108ae018c97881c1183a194c35484ef097618e46e286070c163b0a4fac89d11362a749a88d7711221eac231845d1b3e1afc0af8bc3113e372c57e86d30d72115c6da8491022230740e2807b13e935de23f932e9a7301dc0034d2589d614746d04cfb87260e546568041178533664488cab900e27844d388e1029d306e44e889b18072a740034bed8016001a08ec11d000d2f0636986ce91e31c7436748d383e2028c33e80dd119a234c50189c511e223ac0ea842f03412ee6370928a9663006400347e5914222743f2820c93eb1b7c44f889d13ea1f3a590c6df16412bf60f783950bd605349be8806953719541f88855034a29ee4fe88ed934e23b24fac483000d262636f86ce91b7236c60c8c0302e62f8246dc8db18d2059c6b948f982e6) (q (ReplayFast.packedGroup 6 0x1ac431e889d1b2219b46a086151aa1364625d86b90d6218f436185191afe35e26c4c4bb0cda0eec6a04d879c660a3c7d34d859c6613a47d34d7f9982207c6684d7989761ae4358863d0d86146471c8ed71f6648941478cc102e630a26adcd6d17f635c45818b0a8cdb19b47634d51998a206c67a4d419c7213a47d94d3fa526099a69dc76b0eca035a69ccecb0c2a3eea697cecb07763eea641c8a11136320c63f8763187d34966c98d910e4a3342688c20d114222746c48ccd8ec233343928d8a9a0307b4088839102a11f1e3e386ce99f70494200892099b322649934cab863e03da60ec687111d306e34685d898070dd4199841f02792fd62ba832701f12e6620288689643158c97649f58012002c0df49db8ad61964363479591321e524e1c57301ed25e63e5866110cd248e44e83a50f7e2052490c1f50389238e13592f491c30c7c16048df88ca0cfc15d48dd87e2214a46bc00f0daa344246ac6db0919234636d84908fcb1aac35785188ef717bc34585650d8d1cf638587868d3f07b41f2816d034910f600b92f687df07b41f6806503510e2644a864d0f662152188c46b0b5e161a103c3950bd61aa49b1814c829f014c26a406b88ae117435c86bf08c6226c44e8a9d07de053c46b806b00ae081c21e85c307120c446da81c5183a045469d873d06b910f644d889d029e081c0358057153a2fb2188c14f040e01ac02b88d707de227444d8a9d1d2a001c0068cd8840f235c1f7889d1136227c6e584630d861afc35c846108ae0e2407d8b3503e20c445e183950bd6081c4ee88dd029a040c2e181c50d3d0c4636186bf11ae053c44d889d08c2118c1c480fb166a01ac02b83ef113e372c54e80d711221ae422e815f023a34ec003838f022e047c60e8db50bc61ec471b880700ce276c6d089dd0a3a27045fa420791362274361846108c60e2407d8b3511ae035c2b0831303e2053c04f88910d7223444e080df0c0e4d2c0108721195a14746d088df2586081c188406b80d60e2644d889d0712053c0268c028713235c004801300220e22035c8d707de227444d846108ae1dec035800d00160aec66c8d011dea38dc1458f4280d71ae436188d700d614540a78059183501ae0a7877b113a226c54e84630d72118422b8da111aa0b0468087e5087a01ac0068c1d262a070a46ac89d0ef6228423084570ea60aec36e825526751dee44e889b08c61b0c230845701f62cd43bd88df11aa0b0246fc89b113a368468080690fc9235644d889d0ef63684361846108c603ec59a81f111ae053c04f80d71142224422b844f0e421d4c368934b05761d3498e89c71a561c3c4d382f711aa34a4303937709ca3cd478982cd1f151dee36188d70d72147436188d7113e228435f84b90ef61b7437f48d7829e027c44e889b01ae228444f889108c61b0c35f86b908c2117422b88d71836013402a805700b2070c60e81ed11c203ec59a83130ac2244c390934b138e269c46a80df0c0e019c6d088e311be057c5e180230222361c9798db491c7226c44e86b9029e235c60d805508ae118c02681c3183a1b0c230889f1142015c02c88e101f62cd406b81ed013e224448987212696271c4d388d50c0e019468080671b421b5435f88e30e024bcc962813292271b0c35c846108ae0b0428c88aa91c71b5469f48e18daa12cc37f48df829e235c60d804d1c120fbc74a889d11361ae402a845708c6070c60e8057113e372c36186bf08c2117407d815f1bc62cd45e180210046019c0328cad1b0e368468092f3258a32aa46bc3ef113a226c44f8dcb08c61b0c35f86b908c2117422b800f002a006c00c81c501f60d740af8c1d166a34ec5e1810f1d2a378c3d880231b6a11fc6c348d38036001a247c48b091e1b6c28c483585ca0a1234fcdb5022230722cccdd908e9154600892f088f300446a34393802204c21c4c3ef113a226c23186bf0d72117422b835d02be33642e18d3b17863a540898db48623018c44e889b153a1b0c35c87210726147460e80671b41053e44e889b153a118c36186bf0d72118422e8457029e03e459a84790d3e20d41c4815f038a2f0c60e855102220c446da86e311a64bcc6d08d2b00ce001c47187e527224c7413692f4871320d4450889f0daa16641c486fe8b33235c230844f113622743618463029e03e459a86b10a9a25e417d8dad106a1b5434f8a9d1142001c136805b04f6079c3a78c9701462e621c4c8a111362274361846108c6053c07c8b3511ae20d436a889f11c21c04081846d08f2035c2b0831303e2372c44886bf0d62115c3ac939124421e5411382bb1386354468089c5071210f44ef88df131a4bcc6da85e3100a201c3ed8d5b0f62176469d8577029a16645e1864f02323072470c83508c2053c36a88a1113e117412d870091af1a7c44d889d0d861184231814f01f22cd454e88a10d62113c69588e327220bd438b877f26aa151a469c8350dc634fa41ac4790d86053c450889f0d7e12e49c2877a8d3f11e40a7869f0032005c3bdc6c3113a226c35c82990da214746978da08d3f11e444d889d0d861184231814f01f22cd435f86b908ba115c0af81c517863074470801b062215467048de301a238f223cc14f113a226c54e84630d62113c23c8c9703ce4ca4978935b0d3d11e644e889b153a11e4008935708f2040c44e889b0aa2) (ReplayFast.packedGroup 6 0x200644b8800834f07b40d341a583da06920d0c1ed0341068e0f681a2835307b40d44877912621da43cc89310f1200e44b880281c307c407040dd83e203723c8c8990f211e3e44c878e8f2f22643cb415183de05420a6c1ef0299214644a885090ab225442a484f912a213a429c89510a51e4e44c87929287254c4a148ef92a623ba4b4c9a7130125164d3896891ef269c47b48c7928a231a45dc945117523164cc88c49173266445c497b938a25ea496c9c512591bc64ee86f0931727744c5496593ba259249bc9dd126d26564fb89949327280c4c94397936e0e5a4d1c9b7139d26864ea89ae9183275446048b793d222da4cfc9e713951bc64d586f08d5326a4354499d93461aa24cdc9a10d51253e4cf86a8929b2674354468193361a02222c94f088924e64a68444872f24e41cb493b92760e5a66cc46724b507460f581d083a707ac0e941d583d607520e7c1eb039d037e0f880de83af07ac0eb4cab8aba33624fac1f513e9022e0458cfa96431a145904c1d913630724bcc89d12f12e6644e8b98938707e4655492983f2270a254c0150951238e00d892891ab119c46a414f88d2053a1f5c3f511c50e261f5838891a3119c4684bb9802e2ee2303c1f10c0d1a7e325869ea54322649a5529b88ce4d0294cc46726014a4e2fa92f2a51707d4986528983e64c2a943c3a126114a162b592eea4eb004c94c526f88ce4b32931c89d2565497e69d928881f707e407d40f583f203d207cc1f901f107060fa81c0891b119c24640f783f203da0dfc1f5037d06f60fa81bc838707d40e144d788d2135a3d4c8a10f51122e233848a8923119c248458588d616122c1c46b0b05487644c921c8913119c244458788d6161a269c46909a5136e23484da82bf07dc0af44d588d2135226cc46909b148fe387925e90d72274435488f9136223a40ac89f1029079e0f981e6911b226c446488b9136222a434c89d10d1219e44e886690cb22744324863913a218a91ac051247d2fd60fc8bf491af119c46b4fb788024b52799c05f25593c9e08b8f32929708ec222894b121b27744864e858f12147c3c14951888a1aa496e8950928f11141de893d128d3826222895312a1358e0ec80c68a9f013407180968a9301546b1446385a20b3c8af42ff8a9e1abc2a442f985f2112c17f4117822e48d47048e8508c50a6660682989d0b1b9c7048e418dd63eda6cfc6d10da6367c7b74e058dde3c7a6adc9bd1257280c49541179bf63b3c08b8e0908c73dd4172c6e51ef5045e76781170e3a356a08bcecf08c6045c704844f08c20bf435886c30a9a1ae46ad846900be136c7938284822f0b946ad846900ae1afc35885d91142227c35c8e0508d2015c1eb81169c0b18ec26c8e05000e3a1472086fe9d0b1b0c35f93371d093c063778f2a9ab71b9c35c86b10c6e1afc2ec8e091f7636246ad83d71e0120d602b88348b1311ac2c44dfb8e3637ea4f7c6e71e3d25d6261882713de25d291fc71105560a0a172c37905c9489691f84c285cb0b9411644638d7e1ac42ec846306f208b40a282e5260a48861eb83329e4f0f5c31d4f019c1249d2687c6ef1efd32ce6598d571a1d3b3e44f889b2635343e44e889b1a1d3b2e0ec80071bbf377c0c6411783b2062c09f8117000d3ace0ec931e9d0b11f425c4e3d80124bc2704ce3d1c1239d61eb8e5f86fa0cca72cc58f08e938f69108e591c79390636b86d11c81396637786ed1ef538f671e8f269c13226c44f931b1c11232e4cc88ca9c13488470486c31136228438b877f0d621e04176854708d21b3c36a805f24421b5c7248bed08ba115c230844f0dda3a9c07e8e709c93228444f86c30d7e118422e825b09721c1a720c46108ba3814942825a9c7b1bac787495d9332257423b4e099e4e1bbc7bd4e059142227c36186bf0e0e1c0436886d5250a12e26fdc89d1136368a6f1d22f1e7d377e08b813c9bb3118c361846101f2002407b4dc98c62136a6e3c89d113618bc41b49ed936e27b26c4cd891f6d36ee31a88369b233dfc6c88fc49b73115c227891907bd35ae6d48d6b1ee936de450889d1a2e1c9468c4db59b6a0b2c1688f3e9b6b4e347804db3851a099a6d6c84500d536a6295852f1ec9368e1ec88389b3f21147bb4d918b923e8a6c4cf750b923e626b5c5271f15020604082c49ad3228444e80d71b7e206c6b64d5b913a226c6ad8d571ad620646b448fb93ce23ec0ff4d678c2a130a6adc89d1136356c6b34117a706118c35c8457022d07160ec8144822f045c0e2491f923e209c4a289f09a37227444d8d1b1a3235e640d881924fd358e0ec80cc9ac3147c2614d5b9b6e206c6dc4d57903e20740354d0f9966369440d8da29a0f3e9c2928f6e9967227444d8d5f1ac620646b04cb1913a08346ac88191aa9320e2718eb2960732cc3b08cb091f3385c1478f1c814f118404f844f05f612ec35c86b108ae0f7c31e88f9014e341c6af82cf1a71029e25d86b90d6218f4231809f260a14ac69c8c61014e342247cc4bb0d721ac431e8463013e4c1444e889b1a5e0b3c2958c831a36346468a881b11f1244e25d86b908ae118c0e189130d861464450889d0d62113c1ef863d1b22343c6ad866d160a2fdc6ab8b031ab119b625d866d0c2a35026adc8a1113a356a687cd910d8612ec35c8519113a097c6c48d0f103635e26c8c4bb0d72))) (q (ReplayFast.packedGroup 6 0x4d8e18e82c0a6bf138c9d2531188d64bc2761c46b2629295e02a8190847f295c11f8ec2a4af0fec18a84649d871bac8fc423f8dda295c11f809d1d86027436b87130e4212ec12e93c305be34ac87382ef24c64d8a80bc8411072196c9e54f67851e099211fca57013a1bac11f8ec384864f0a11fcf671ed608fc8c04ec19d863b04232423f847e006c3718217043208a411583fb05de0e642324a57a4ae295c37686eb013a3dcc0098017202e0a3c988501781fe405a988c09d1ee6005c9af8265123a4a04988535f80361bac7b9c6d71ee63dd48c2824321ce085c10c822b062a0fec1cc935ea7e31f2c41f4a578dd6295a9bec58f0f75295e3768a56a6c7086410b833f26f9295e04e86d70e264e2c52b926326c54fbe2c790b4a7db13a42719028a6c7027436b87130e4212ec12e936305be090c69582ef0456086410b839926fb0fec97a84650d761b140fa81f90a26025400286cea6c7027436b87131e1e3c2c9b1916f26fa094c12793e908ca0f3c9f5c4230665295e04e86d70e26295c931c0030d9d295e04e90e727161b5c38992570e423c3c785936322de1b3c52b937d049e4fa4129846511060f3c41c8331069a498a9f4c34526954df610c821706960a1c9be90aaa7cf0c843d453e5a5b6201a9f1c15302614f8629384bea623478c98890caa7a703fc8295389869a0cba92bc2c7013a439c37686eb230a495c8c0537da6fa4c429b1c4e32711495e04e86eb0dda1c4c9c2916f27a6138c36b8f0f26c643b430884c127b2162c2c8858f2156461c1ad821924ae0cc41978253049e4be29e9c017277703fc85553638dda1bac389938522de138c7858f0f058e02749dd84bf0982147c30087830f3e4d8c8c3858f01fe42ac9f0902b051e4f4a9f0c6d713ee0f2412993df86a208629b1d36304a64f761a98d8ea77702744b68955262242ac9ec858f2776461a9edc19500e14f664b6895524554eee1ad8a9aa75f15bc4e153a38b2e48aa9cfc0ff21654bce147806ea1cf090c114495da74625da04ec6e501391296259939e813b02749d786eb2299027625290e7275e0274375914109c64eec2c584e325e6257448e53bb8b0e1804260897711524bce97993ba813b4f248734099813a000404c53d7907e20e42138c1ca75f4ebc25253d5908220dc1fc886aa7a74df423b53d1844e4c229e5c3ff10d54e561cf8814a1cf12949d790e70dd64522452c8a511fd129637684a527294e9626086010b0e162c23b537f8c66161a742c5a90b0d267636f85ab0921129614693cb09c61bac376939d1e1a3c243898e8526fe23fc4ac820303fe11dc2f084a5123a245492189ad097e130439785530cde19144ce921c894b17841c584e3051a099c13283e308164e94182896d129612fc26084a50cde19144a853cb8dda4f2a9e7c3a910294f2e87393c327964f36375916ea7974e749e4c6d5278f11ac43d53c584b220529e1c6eb0dda4602314c6210c521b1a9e0c01509194efe2d58584a1cf1b9487353b18af611da9c9c0e50125439e9c993b10202092496e90e71d3a3a7c16f92ef06e60f14232424984920dc411553bd8362062a9ddc269058e4bda9dcc8c500e14ede1ed89f6a76b040487153b38ace1ea216fc2df048e08a29d8d393275f0a341bc9308a75b0de411548cb919624729d5c00f008d4ea6259926ea74f231c4af53a58816494c4aa89ad040607fc239872f07c60e2c182855d25454e4e3769392a74722a413253a1846207fa9cfc00f24dd4e4e9c9939c9ab7356c16a539d8dd64e6e3729184a72f23dc22253938dda4e4a4a0c8f712814e4e9c993958dd644a29c9d38b051a1c4c375916f09c63a1447f820302020cd454d90eca71f1b5400a926f091a17b432f86c6a71b1c0c37f83a90be220529c5c71327094e269c2916ea67f4cfc198538588ce1b54367538182a6002c024537f89c611cc9bece8512b14de614689dca6ef15ec26053758596099284dc0ff21354db6080910aa6d70904109536783ee07cc09f536387924d3a9afc42308c94d7602a935183b203129a5c3c506610f261e4934aa69f1c4c420883f1106216c232534b87aa11929a4c5ff02614d1e1ab821aa68b158495153418cd21014490533f91524cee1d78266a66f1ecc39849d993b24d0c428423f85be08fc114532f8a1a1242994c4e9264f0344037531b869e2a6a988c4e30b2211da986c05503b2152406382dd01f527761338203075e2772985c8c512393a1691489711342099425f872f058e3a12984c22d04560b1c1179300a60b0b1c132530184ca4bee93481fe90b3216441f52f786f208b2979c3af25df0de419952ed89c6491e92384bea5bb0de499252d992b24b564d08730a59b0b1c11452c3809e005495dc467000d4ad62338988a5670fd416052ad820243b292dc8430f121caa6e4c34d15353406371801b092133ee14784e90e612bf608090de95370f6c1984a03930611da4fbc04f035606424f4c4e9097d279e3c386011ac1277619a833093ab0cd410149cf83560044099499d9a8626724e5c5b70dbe4a6a489c25d1225237e1fd88de938b07b496c49b783da4ad2053c25d014d123e233848e840f07bc10349af8bca2bf24d5c1ed153526a602e8dc8934f179468048dd912a23724ccc8972691260608b937892a70e8495d4807912e201a402c8971009) (q (ReplayFast.packedGroup 6 0x366c783541d80d6228444e941d1a313e763698f9ca8670cd44e752e1835604ca90fc11f113e226c3fa86e9243d3b4e7678ed29ebf26843974ed39b76493408f88171da64954702886f1142227435f86b90da63ef442286d51ebe16e42c7875b1b61495606b872300d53b4e3728f9f1da63f163698fbc9da7211439889b325021b549338f5e9b773b3c7698dbb0dca3f12769cecf023e3b4c3728f9e9da71b940808ed2a49b029c6fa4dbb8d92227444d8dba9c93017431884d89b8f20646344dad80be0a0a4d4cf4b1a7236b47a147cd80be0a1208fc6c91b8e113c365811f1352115c08b83df1c92014c26b87cd06660de4003943701064932724ce490d92047c08b80a70d861ae428e84d700b21f32724c6c91b8e113c365811f1352115c08b83df0d72117437186df0422070c19887cd06ba016400c85ad023a04b2108c05309fe135a08fc211023d37d63738f6e89a3029c7b78f57094637d208fc6cb0b1216142688007090e1b4c365858909a2001c2c286bf0d72170c92a9433023e050c1bc8e4884231b2c22e845725c2084437186df28960d74090944d0239084697086d304214b8608b86c91b8e1b2c22b844f06620cbc1ef813b00ba18c4a1a818d000e023426c42118d961afc35c92e1069608442e18007289b13442c352e1822e1b246e386cb014e1b0c35c845d08ae113c1ae92e106f20ccc1ef86310aa2017428e84d8a5c3045c36586c911421b0ca1b8e4925c201645f647cd8d92371c36586c30d62118422e8457089e26a40f383df06620ccc3e683790272512c36b86d31c920d740058bed00a603dc02186f50089512e365845d08ae1b8c36f835d003216b40038587025a014c94547cd8d7e1ae422e84570b0a04fc3e681210b861b8c1ae4d7d908a335a6bdc8a1113a35ec3928d7ca8931ca4132543f8546004c10b52e59b6a397270dc0a708c2117422b844f1f663be41468f4a9c274b9470d8edd051e384a70dc28d0522386a7c9c0190919194600686509ec33e4c2718f60a6cb069c998d31d11c9320e6418ebea63b4d840e9530d913a226c986527da4fa12fa986c837107218041d7927e8ca3090410b40a7814e12749b240a7814e228444f889d0d7e118422b844f263a1b6c37f8117096619443a7874d0a1e11f415d8d2b05ee0bd4a1f80c1260d194644f88a1263a1b6c38080a708c2045c227870b05ee089c32886c30d62151417d870d0dfe12cc08b86c308ae113c66c930d2661511e3758fc4a8830a2c989531da882029c450889f113a1b0c35f8461089e1b4438086ff045e0a6425c82f704aa1c2c98e874f09ba0a1ca2392411db21bbc772544785323d3c3778f06a88b255448a5443a4823b72a20c6511142227436186b90e221b443a7874d05561452a1fc8a111364dba93cd37124f150f636c86cea8771c2c367495d92ba12faa1cc461089e08ac17b4d399a723cfaa1bc8a11136118422782f705ea15043bf543588d21ae422b8631031a161c0038125124150ce35f86b90016170c2c25335a66a11ca791c6e91e45247e48f8268923727b448d5431875e20e2a17c4dd08e550b62c7857ea8571c4495e54298e220aac0288280a84f1b7436752fba5f6099aa0dc1ff1206506c47f5425a4861302a11d343129d50866a188eaa83f03fc748541d8ec2348aa0dd2432452130c6ab82668ed31da43af80d69e03016c1ee82849ccb342440d8d1e9ca3131431b4e059f3e21bc7d14d399e9621bc7a34cb387ae0a12264c4c9000d23ee4de8a01254d182609d80ca814f32cc3048f751c0a18243288cb31f16045c79f889f11421b4438086ff0d861ac42a2889d0d72118422b844f1a563bcc0538d6b1cba23ec7198d8d05760a2c064874f00aa1c3469c8d2f0c7a0f7c66248fb9966182432880a71ad639743688cd90531029e3048cb31a563bcc36882990ca23e2c44f88a10e0208bc36186b10a8a045c44e846108ae23ec15d850f002a1d342488cd90e1a029a47dc1171e7e228444e875309ba143c25f8e3312da0a2c47d4cb38ca21b0c30486b10a8a045c23084571966394469582bb16061b9c7938ee50516389a728c6e70dd23c3a68dc52b0a4a39424c0c11708c2117422b844f1302346c3778efe9a3736a468d8f009b530b3c1668e4693033c9c4c08d1b1efd32ce3748cb30dce3c3a659d41b11421b4436186090d6219442a2889d0532143c00a874d09221c3466c8cb31e4e39447bf8da9059e346a659c6c30d62151408b8525014f4b0c3588457089e50341ef8cb31e96029c732541b8ca250663738f649607228444d8b02a82f350c5034cb58312001a581d23f160632d291fcd3b1142226c66f876319c51946328870f022e228444f889d0d861afc23084570da21bfc3a7874d0e0212e428282550575194636d923e8c13228444d870b0f01178e38784d689e7194444888190c12035c2ac84f3134a179c2f18474a82b0c6407b8e3d01f103d600080f701ea0c8c0245413837e070c1fe8130a823198ca07c3f70385503632b863ca817006c246540988020b02a03c31b0f51501621481e6a80701041d3815ea803033406393ff863203ea9fec6cb000d4fee3488544a7f3231c4bb53ad8dca08fe04e823f0dda4e7412193ac9ee7027411f86eb0dda3dca9fbc34b066108fe11f846b013a4fd638993f38dae1b3a9e5c6330b11) (ReplayFast.packedGroup 6 0x1ae4358811f0b8e18f40e186c30a321b24450889b05121e047178ec71f6618546688c091c26019417680f71635171e2e38d918daa1f9a2e3c0a708ae118436b82c5023e1b0c35c851911361b2445082890efe147c44f889d08ba113c6c88d9f1f663be471c8291097e335c66a85c712d9367e08f80a70d861ae428c820d0d92228444d82890f020b1c3bf851f1b3e21146bc81171e79367e08f80a70d861ae428c845708c20b14364889d19ae384c6cbc05b07ae0a0a6c8c6d7014e226c36488a105121dfc28f86d50da63eb477a8f5d1c6e0a4425f896d24a625540ff8473093a4da26c5c9ad12d9360636488a111360a243c082c70efe147c0538fb31e9638e4147895c8fcf118422e8457089e1f9c2748e1f09c61f9e0538f5709ca38ba144c2890dea1f9a693c4e3248134461bc813c99ff089c09e44f380a2025a144c1170dae047c14484f31e691d9e36186b108c2113c2a582fb1605153e004854e89e7029c08f82891f0e3ba41468f8b0fce08bc0ff88ff24521da413242898fce08bc08f80a70d861ae436a86d30dae144c144811709e6115c23080a7057a227c44e8fb51de63d6479f84e3051a335c6cf8cd489e71b5c22b8461014e045c15e82890d86047c35c86d50a2613cc271876699e307fc666c4bf1667490c4814767841a228444e86c30d6215146888ccd1a9e33c46c544f38daa1b9c7a742898dae029c23084570512045c15e4289822e0a22268c6e91e390a263f384f3014e3e9c36a811f113a1b0c3588461089e0a242a28d8124be1344a0e824b05ed13ce0538d068513047c0538fa70fce08bc36b86c30d721b5428986d31f5a3d5c6c887671dde365c0318769014e3e9c79e8cff09be37543f3822f0d924c347d9941b05121e5c4e3860b12fa2ccc3d7820112064a0492184f309852cce44f889b08c2113c6938dab05f6027c05d8607166533fe36480a70ec61d846bc8da68ecf029c7d38f3d01ae029c3b3876919fe36be6bc8fb29b2f228444f889d041a1d6c6cc8d9f1b2d369e9868fb29b3f1ebc3d68cbc9b23029c777889f113a384c71781ff09ca240c66b8cd525021eb423b4cff8d921da49864cf1851a334a676d2db13351f9e67686d7023e1f9c364889d113633c441b88390c020ebc67f8d3b1a9e362c1468263123a490ca0c84c10ece49526c5c1171e6a14947934d4f9dd214947724cff8dae115c23080a7022e0af408f86c30d62151467688a1113a1ae467f8ce11b4e1c9c23d8d8a99ff1b5c22b8461014e045c15e811f0d861ac42a28ced0fce1ae46a786d708ae11840538117057a047c36186b10a8a33b43f388a10d72337c3918cfe99e31b5c22b8461014e045c15e811f0d861ac42a28ced0fce113c6788ee91e6a0a34581943906f20bda6c4c8a1113a3622678c6d708ae11840538117057a33b43f388a1113a33c429293211e4e3b941468d9f1b1301ac3b08cf899e31b5c22b8461014e045c15e811f0d861ac42a28ced0fce1ae4678923f24be353e3948cff9a2211ee289848508f612049374cf18dae115c23080a7022e0af408f86c30d62151467688a1113a33c470d8f4b19c2337c391895c99e3047c36186b10a8a33b436b87e708ae11840538117057a1b9c772889d0dce3c9c6cf828d19c133b60538df50fcd33ae940847499cb013c0d5809a8fcf1b547ac88a1113e1c1c24e86d71de6047c7c580a71f4e138c23989592452045c7ba8f3f0dde0a3478f92cd04c9047e08b8e05023e1b243f38f271136228408b8781286e366c47dc6eb1e8d1f9e08f8db1022e3cfa2e3c7af1145047e12e8db10d92228444f889b0b8e3dd43c094371b363dec08f88fb0fce1f8c67f48fb814e3dbc365828f051a389c92c8ee4823f1ac435f811f0d920974450889b1b62171c7ba8781286e366c2ec80a71ede36ec35c86d50da61b5c7a785b91eee3b942c7828d19c9171e7678db10d92228444d85c70f0239022e3c6c904ba50dc6cd80a71b12171c364825d286e366c14686eb0dae3bda2e3c6c904ba50dc6cd8db11c821ac435f811f0d920974a1b8d9b0bb20b1c47d8dbb1142226c3bf85410a3e33ac2e485c71cc2099448b927b015e33c467680d699e3047c0538d4f0d92227444d872319da083426288371b2221147e24ced9b7636c420c92a7141223dc08081d299d7226c36488a10efe22746768cf11b5e1c8c66784c5106e33ac40c94469b5f029c6c4c6eb1f5d23ee6d8811f0d92228444d8daf1b1223ec3c04d899d9e227435f86b10bb2362467748fb913a22846d78cf9113e33f4035825d1b62047c364889b0d7e1ac416394371b3617646778d890fbe1dfc2a08e610a3e23ea6d7c6d71b621b2405388a111361b543698daf0f0248bc7d34daf8d721afc08f85b904ba36ec36480a7113a1ac4a1b8f6b1eae3eb42c78d9b0bb2353c6d74f6b8d920974a1b828d1b361bac77b4ed39f5e0a3477b4e05814e118422b86d7057923ee0358265122e49ec05780ad0dd6106433f83130ac223ec3ca4dbb823e3dac76786eb1f3d36c608f924d1b7636c470288451f3938166dd8817023e36c4035921f1c093a5602f828309b20ebc30088249b6336ec769924d0d961b4c36b8db1108a3bd414682911e8638dc02f80ff26b63a526d8c6b90da61afc08f86d50b7236ec450889d00d621bc37386e90eb636c492e8f770b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0423f844f08ba115c23081171dfe138412a86c30dfe1afc25c801b1136148c30482c70f0a27ba304c47f04ca257448e852524863c7c26088ad0e263cac30786151e323b0c75345239e1e113c22e845708c2045c77f82f51c8e4e442938db512b913860538f1d023e228444f86ff093a1c04117846108ba3b6412d828d0966349c7834303823e228444f8701022e226c69583030f0a22b438982c705e2089c3fa84e111f63c9a270c0a709c2249c291828d0dd63dba291c6eb1dc9138608b845708c2029c15e847f09c2029c450889d1136257466f8ce319c21c8c6d744e188fe4c2477285271c890c0e08b845708c2029c69582bd023e228444f870108fe32c41818d0709c2353c14693d1160513861818d6b014e11fc683811f1142227c37f849d181a34ac14c8cb1022e115c23082bd0e0208bc36186b91eea37e47798e5d0a460a340ff930911fa23fc11388b7245200ac1328267019e3364183840b05aa182428c8d85125a333c1068cd5140e1f7c9534303823e228444f8d2b196211fc08b845708c2029c15e8701045e22741818fa71de60a3466f8ce103fe1c8c666430388fe32c40538df5023e0a642368d2b113e2284380822f022e0c0c47f86e71dca0a340ff430388ae118405382bd113a226c9148971097e130c27484e10c020c0c1d78d571076386c91f8264860709a4133830324be0a349684cb1822e3c9c3738f3e994b1bbc7934c839142227468c8c7b92ba1c8c68b4927814e3b4a3b3c25d1b524b922a8c8a904cd11fe3b3889f1142047c380822f0aa230346f98d2b1dd21bfc24e80a71f0e045c79a828d03fe23f445b802d08ae118415e829908ba11fc00c8d771d120d747c78339020e32da3b3c11f0aa230346f98d2b1dd2228444f86ff093a1c0411780a71f0e045c79a828d03fe23f445b802b0532119c3b38491124e38a40688e55000e015475f810101fa3e0c2d68e88924f047c2a88299092230346f98d2b1dd2228444f86ff093a1c0411780a71f0e045c79a828d03fe23f445b802b019e115c23082bd0d724bfc4938ebf038216b40808f828ecf047c2a88c0d1be634ac77488a1113e1bfc24e8701045e029c7c381171e6a0a340ff88fd116e00ac47f89a124521b0c35c84dd0a321cbc031856106261d9c3ac8795138e182c06e809f260a4e423b3c11f0aa2029c36186b90a3234ac7748f87022e3cd4146845708c20af414c8f8b19b21d9a5dac28d26112c7602a8d62916b1c6c78046f58d861afc01f8d8d0b8f336425c44859142227406b8d231032347223dcd7102ca305a144c05b0325047e08f847b0d920a242428e5526e215467b286ef1e25121608f82890d92228444d86c30efe1ac404f854688f7171c23d80130aa111ee36488a111360a243c0847b05da15446ec85c70022121445a86f5066122d635c845704d60f5c0e080988deb11742e385510022115c369835c8aa3171c2a8847a890b11ec361811f0d72029c28984850b8e154602893fc88f7047c05386c30d7211ec37a86c911362284144877f0a3e1e04163930d0b8e1d6444f889d0dae15444ae84bf041a386c4bb8d79115236646ce8269061a0ec41db8bb5163a00249c188b5176e2c7c0f783952689154636b86f50d92226c45082890efe147c3c082c7261a171c08f846108ba115c22785511df2386c65282650dbe00546cf891d122a3f0458e8ed72486494c26193130c223a6494e8fa28aa31b4c44d86c911420a243bf851f0f020b1c37a8cb10dae171c36580a7113a1afc35c845d08ae1b546418f571f5a3b1c2a88c7b0b863a3c1ae85971a6635e469a4c8391361b2445082890efe147c3c082c70dea32c422b8461014e0af42e3811f0d96227422e84e324aa320c7708f5d1af215441468e8106ba0ce465d4cb18c2a0eec93f4ca5814e3d847d94bb5875e355c6584b1d823e1b2c35c86b125e218f237ac5c70dea004c6d346f58b8e36046988f2f0d86047c35c80a70a26364479e86c91142226c14487810efe369c0049383116a37b46d58db10e4a2ed458e8023004235ec37a8ca49b63226c36488a105121dfc3c088b50d86047c35c80a70a2622745db8b1f004600846bd86f5194d36ae6f6845708c2029c15e8af716fe008c01094429b4f171c6c0804f27f934c622e845708c2113c36585511cf6029c79e88a1113a1b8c36f80151b3e3b7415e8f4306ba4c4424083391e72164c6988d330e4a32da6c0cd91014e047c36186b90d62115c2278d811d5a3d2c31e83df0c2a11ec658c89d041a364c40d8cb09b23029c79e85c7023e228444e86b90d62118422b844f09ba138c92a8f2f0dc61b7c00a82bd1e8636447a588451b3e18f41ef8ead0c2a36fc3938d509b3f115c23080a70dc60af400a86c91142226c14487810efe047c36186b125fe02ec2a34d918d92227444d88371072360402781810135171e364889b11420a243bf851f0f020b1c2e3930d113a20e41ed8d8191362274364883711420a243bf811f0d721ac4230845d08ae113c48c86391bf649e477f45c78dae364435c86b1023e171c31e84570386029c36185190d92228444d82890f02118422e844f058a367c6928da71df23b5c71c8d8105220bb45f381e702ce30a26d3c0a708ae1184162820d113a185440c8e9f19ae0a447064d25914222746924d9f814e115c23082c51b22) (q (ReplayFast.packedGroup 6 0x19ee1728039023e11a436787151a56489c78f44cf88ee121694089d0882f01ac450889f113a33f467c873119c226d42aa88a904c61f7420b8309090a19ea22ec3350f750836234925881af0b9401c811f08d21b3c38a8f3f022e029c450889f08c2115c1d7833101ae08346a582bc841b0ebc01c811f08d21b3c38a8d2f00ba045c6ab80a7041a22b44b38d86841b01ac1988039023e11a43678715022e227435f86b91aa2132c3188f99041a492c1a58fb50b7a3a442c98ce8841b0cd401c811f08d21b3c38a845d08ae3bcc1068fb506ba133c3dd933313a5133e08f858b0b1e4a6c7ac420d8072047c23486cf0e2a3734a0f40d79aae00e438a80a71136118422b884510363ed406b820d2496234a242d4170f290b9601c8469023e1b3c08b84cf090a211440c80d70e4a00e410684c70ed2366c17247698eb2029c2308457089e0bdc58182bd24963c8a242c06b0eb2228444e8461089e1da424282f70eb6348a242c769022e133c6ab86010eb223e408b803908d2228444e8461089e12146ba82fb04ea016498a81d906f2377a47cc75b00d5133e3ac803908d2047c450889d08c2113c367891311f6366c17b88f92496246449384cf1a3e1d8c6df4927a4be507248cc117108a3c8a47cc75908c2113c47d8d9b05ee047c01c84690d9e23e40538457057a11fc581828d0dd23b6247dc117023e00e423486cf122621bc47c80a7113e2274230845711f63bdc15e892708fe48fc48c884510363ef413187d1122a0cd44514919913a362467048fb822e244c43787590072228444e8461089e492c7de8845123236fc267925f11f6507248cc75900722274230844f0ec61d8469582f71a32133c68f49138eb200e4053889b08c2115c22780d700d6083439284c70996369467b8d3b057a348447dcd2b05ed23e608f803908d21b3c3ac80a71136118422b8ecf135234e492580d700d60834469c2bd0e4a132c67b42e58dce0b92456c0390e3a1c546f1447f8072131c267847e915732a423a41179efe045c7a58039023e228444f889b0dde1b9c7958fbb0e0234ac38a8efb1c364f443c047e78cfe106497e47df8ec21d8c4ae4767981231d40b28d548deb0a3c92246b1978e30c40b68c248cdb028c050895c8b8f1ae422b8019002a2482291c71b07ba0a0a270c1a70c0e22bc475420da4aa083223fc8a1113a11fc6688cf50e4633ca23fc287114222749118d2486070e542f588050f2a0a666a189de817f006c10b403989c200e418180bf022e11fc35c86b1053236e431e8523058e1bbc2e34609877609a22e3c0a7113a3dbc7938f7f1d760eec30a8d7104d235a448e87232849148e18184e10072045c361811f1142227c37f86bf0e02095425c80a70a461d6438f93848a4702fc450889b0a46147c3c292268a4702fc05385c70a461bbc7b745c7817e0c0c687452388fe02fc18184e100720a6465286b90d6218f408b8db9113a1bbc75d83bb0c2a35c46b487250e464912270c303017e087408b847f1142226c36186b108c2113c2a382f50f0a138429189811e7d00e608b845708c2029c15e80bf043a047c23f88a1113e1b0c35c845d013e00e438086ff0b8e096c00f84b30a26153c3f38e13195e2bdc1068cd306121d8c2b087950e12037a01cc303017e11fc01c811f014e228444f87010dde08bc7b78f271dca3dfc146941a807302fc10e8461022e113c17b811f1142227c44d845d0a3e1dfc36686090cda36e402a80070e021bfc01c825a8c130c0c05f821d022e047c450889f0d721ac4230845d0e021bfc12d80391d8636e431e86088cdb0c0c35c86b10c6e182608b845708c2029c15e80bf043a11fc08f88a1113e227444886c30d72117438086ff0b8e096c53384b30a26153c3f38e1315ee2dfc668820d1982335466b8cd303e2155c18985eb072a19bc324840f07ce25422e3c11f1142227c230845d0e021bfc01f825a8a47045c10e8461089e0bd405388a1113a1d9c3778d171a323dbc3928c7a89c311fc68d8d6b1cb90c0e48c80be8533015408f88a1113e1b0c35f87010dfe095425c846711a502fe08b847f1142226c36186b108c2117422b844f0606147c2a28547017e1c4c9b887811dfe0b1c98640bf817e148c44f88a1023e1c0411786c30d620c0c2a3851f08fe029c7958d2b05323bec66c8d4119e102fe291811f1142227c37f87010d861ac418185470a8a045c053846108ae205c05f8d2b05320bc437a82bd19b24d7405386c30d72146440b847f113a1ac422b844f07be18f40e188ab1afe19b46a840bf823e228444f86ff0e021b0c35883030a8e045c23f80a70d7e118422e8457089e3bfc27082550dea12e42338cd90036001c16080bf018201544894523823e228444f86ff0e021b0c35883030a8e045c23f80a70d7e118422e8457089e148c77f88f909c2004c0268255260d148e08b811f014e34ac14c8cd91c250c0e08b847f023e029c450889f0d861afc230845d08ae113c38086ff06063bfc27082550972148c47c8cd91e1e029c78e811708c2113c17a8e472722149c6da8db68a470c0c78780a71e3a113c22e845708c2045c77f847f0a460bd472393910a4e36d46414523860611fc0538f1d0a4613a470b889f1142047c380844f08ba115c23081171dfe138412a86c30dfe1afc2e3452386063c3c44f88a1023e) (ReplayFast.packedGroup 6 0x19fc5d68bb10eea20cc6974bab83ee07cc5b081f516860024008801300022eac66f818b173605946f28e9d0212042c4558cd504623a8a66fc1f703e607d45a18109172e0ca409e4bab9756337c0fb81f5168607cc09f813d099a2ea408a8329172d337e0fb81f316c207d45a1818b173605947584bab83ee07cc5b081f5168606345d581671d61312e5bb8c4b19aa3c143778f4c993f1b4c4048704989700046ee80130012312c0108cdf19aa0df46f486ed1bf9326614382029897312c22d81f508be38146fc8be29897116c0fc81f303ea117c0fb8de7004204f46258bcf17c6096c11380c51c1a2fc2625c1f703e6379c09e802108b607e422f810f193e3264625825b044e03146818e0d8142390a64fc1f703e604f422d81f508be3354194825b0316327c60f81651d39234e46981a89bbb33546ee4e0788322ec2702c111021e22aa6fdcdfb0449380e2c58335025d133636086bb099937766ee8e149bf70d7c09e4ddd8dde389266fc1f703e604f25bbc00108b607e40f981f508be07dc00d800f002a37745bb8ac7179e2d0c0108be3027a096c11380c51bf62fc25bbc00f002a3774226845f08b6115400d8e1116ee08c466f8e1496ef005400c8e07020a2dda6fdc0a11c052dde007801b08b6117c0fb8b771bf3335412d4cdf802a087466f40bb8ad202ea6fac3a1073208aa6f9c013056e086a6f6c34b0879378e02a81d91d66377e0c58dd98cba24826ebc043009215cc4e142c3865e0fcc19942bf857e114c1614dd588b211441cc821904261b741604dcd862e0c6c44e4dbb862615843ca4db988d21dc42b385449b6f11ac234868b0a8e1af42ec4db5814210540eb4db188d24ba26d7c46708d2199442b851290070e544014dad9b5a0ccc20f81e71b57174c6d54dad884a04ec0f38dab8d1216226d4c22d04560cbc199841d062e0e841a4811e856b0ad4157811e855b0ab4159811e9307260c23a4da7884e1a343f8888e9b4b0ffc4bc4d9fa686242a328c7150a82135a1bfc37f04590906120800d0dae439c10c86510456108c1cc80389b3b1b8c10c4d9b90ca21ac355865b111e21026ccc42d0d2a079a6c8c65b10d136362b480fa9b130a8c14082830ef635aa05dc319017603da6c3c6871066222a6c2c71d0846106c3e64619929a264c30c4d818d2235fe213888a9a371a0c68d4d7b89ca11ca6b5c013054650fc6a08d6b043535e6a1188509ad70fcc6b54d778e2e0a026bac71d19ea0a0420e8d6b862e047a6b4c6671241355e33189209aa3086c1d082169a9f003412882169a9b231c4da4d4b801a094410c4d418546004ca1f83a1043534ee34781e69a7303440154d2b9a5600aa69ac65f089d34ce10b83fb0431146e02f84d68a2f146c35b85169a6300349b54d2f8d222232695c8bb12bd349e25184729a4b1a1434585889a4718bc2c44d1d8aea0c9c07b94290f51346e2f785509a331c443674d178e2e152a688c6590a29343e02f871d0f9a08a41408d0d8836341e1cd8cf099f30a14678828099eb1c746d64cf1863a0fd408f4ce38b2e11d2669c1f903ee334a66fccd51c29334e0068cd299ab07cc0fb8d1099a709040214ccf802e07d40fb92b0999b07d40fb812c998f1d3c3a883ff196319944334caf85ce08b2654c5ed194b1a2c2274c8390fa1fca63dc62f09b1303627184be81030c7c0404c01869a0cb2581c04d01c600242a7809514cf10040e04a0780b21c6426c49f18fde4e524c0c725130127be3898bc093b717542c249a98caa4d0c95292d710a6069c1dd829693030c343c949678d1a109c3f8888a92a71c74142828107ea0c7c16245e389fa178a496c4030e9621a2493c5ff0756057a48cc32701f51fe62ff85f30ff1244e5e0886a91f7002c004892091f306dc46fc01102550686218842f0342234e6a6814c915b1a3c94448a1851e4bcc9858264913f0ffc367871310d122763658700913718bc2c348918a1e4f023bdc0510502107414146c78f321b0c215877e8d871e643c146bf8cb2197c2c346b98136025418f80f88cf71e643a846718e1a4af201cc03924ad191e01c934e8c5300e49c745c7807218a21e4c0390791154601c89da89a300e43bd44c78072237a23fc0391c41119601c8e6c88c300e44a9445780724be2227c0390d8d047e01c846480d70a7c1404039807201ac38c8469023e1b3a20bc2cd1a1909d6396872b050e137474a411788f6323206bc167180101ae01c8469023e23c401c8469023e01ac053c7150d9d01ae053806b01ae0b1c97b932281af029c0358fa701ae0ebc199837909a1035e053806b1f4e045c79e80d71b363ebc437891f0c02047c01c84690d9e11842278379066608b413a82fb00ba3b2a172cd0b1a1a206468440d7814e13447d3406b822e00e4234811f113e227417286cf0e2a3cfc06b806b108a3ed43e8924b066a22b477988a5040501ae06b82e50072047c23486cf0e2a3cfc053846108ae19ec15e88ad00d61374263841680d700e444e8cc704ea017408b806b09aa1804412855113e101ae44e88a119f2335c2ac8161113e33f403580390e2a375c25d88910d7e1ae423f86710c8e226c2e3801500224e0c7ac8e91171617ac4a689930c3215dc2c885bb19d1171e44e86c308c238cc2758f590b8e003c5f580fb00ce2bea44dc0390fbb01743b4c469000d))) (q (ReplayFast.packedGroup 6 0x1fc42c440d78d6607cc22681f7102e035c44581670fda1fac0a0416781ae1aec22a881710d207cc0fa836502ce05cc0b6881d17bd059e40b86b3089a222c3ed888d03f207d44258605108e059c56285610aae2ff43b88bf88c0b1814306484b83e607d4632816717fd211e0fc81f315c215842ab8c630ee23172306c1f303ea07dc5a0816716bd1816306860503d233b21d9c607032e05321b2c8170d66113406b888b0fb6223435d845510d207cc0fa8e1307660ee442383650cf330540b28c8a86cb38543ed81f903d207d444b83950bd620144eb89df13c64e1c6a18e09109633b460b81650cfa19e45688c0f18220d94183877d0fe22fba60bc75903f207cc5768dbb060e32243b98c4290971d640fc81f3109605945768dbb0aae32243b88c7c90971d640fc81f515a236ec2ab8c130ee2303a423c3bb0d76115440b886903e607d470b8a39182e211c4258fab1e761c5c5e04e1782ca19546464e1583e607d40fb8b6b02ca2d32676c897072a17ac67688049c271d640fc81f303d207d40fb8c61161635c45fd8ba51ade225432a83950bd620144ef89e11a8636ec6b687711abe19f42ab89a481af07cc0fa88db0d76115440b88691c22035c0f98c6103ea058c5fd41d7870e4e5c0eb4e1183e607d440f881b022d035e0f981f51032035c6334e0d8d661b1402b805f0a95381e0fc81f508aa117c15e82c500a2381600a80949bf33af470584e91d8937a61bd83329bcf045423b4de181fa04048524ddd862a0b1242cc65910b1299e32e8a669ba30f0c1984db587820cc26c3c28b03fd2f3e0f681f103d62af401e8bce9b0707b40f8806c9a0f0e8c0908d038bf2057a67fc7170f05337e330840502362482654c17b18e719740e14c71911627bc447451b8e3a146a637c0911ad131ae18f80fa98971c5c1768284983f100c18a82ba97e31c344204be389b2158c26d4bb18e1a215c41f4baf801e122a5d6c28f09d234fa5d5c3d727ed2ea62c58132974f000498b4b9787ae33d25bbc34d0fad2c660068932962f0ba416c811e962b00549974b1186620e641994b0189fe1352563c71927a92ab620d821b1a0e363a4dbc5630d7e162465485869307167c93749418e2a136a471c46711c523ae1e78377066523a6004922c91a7178c34284d88d470dbc1a1832c8b3310341df894103a9163604c84c50579133614881fe898b07e40fa8013012910de43e877e8867163c4c1942c885f07e40f980c6839f21142cb83390f7506a675b84a31bc9068e40487d083434cc40d2414b8d8207e40f981f50d7607dc5bb8ddd0022052c5638aad15c60684088810f16222c042e187c50f961eac58a8b17072a17ac1f8865526ce13345898167034e4f9447441a183f207cc0a58ae303ee2ab40fa8ac71bba00445bb8001089a4d9c0d084cd1622193c2f2813d034606a421781d31cce19fc0c581cf163110be0fc81f315c607d40b18ac687df24d49cc41a991e623d49528935035210dc0a641cf8fe2361a0d1c42f0862234a0d0c1f903e62b8c0fa8ac7031a2c4c0b38e6682973774004801100262ddc000845b08aa117c2268bab1bc2374473f8e6b086600842c6814b0d3a192c32788ab0b320e341f4830b0346058c0d089b6834707cc0fb8c6d098a31aa0a5c0011bba004c0088009175610cc2c68de10042115422d845f089a39ac5bb814b039e07cc60f8e7f0d821aec2f285eb115616646358c7107d20fbc2e187bd0df223b43d58c7318de27f43928854829700046ee8013002200245d584330b1a37840108b771cfe115422d845f089a39ac6e881f303d207d40fb81a30d321a8c2f2814b08ea22ac2cc895707d20c2c1f7813f027a241c47288eb11da0d7c9b088af088a36d406e8419039208947338e71031a062c1c184cd1b0e360a0d1c0011bba004c0088009175610cc2c68de10042068a2c6cde10042116c0f981f508be07dc5f1825b19fe07d40f98bcf03f203142c68bf0839f3774008800917563784219802108b6004c22f81f3034637e460f41a388aa116c22f844d1cd6116c0f9845508be11340fb81630346068447288e9027a4d8449a835f039e0534050838d040223f4483822519aa39c2219c1f303ea07dc5a18b6102c610ca2c6c0a11c7510ce0fb81f5168637740088bab16ee00040f98e67031a163432784328b1b07dc0f98ba9098b133409f443383e607d40008ddd00222eac733818d098a18cc009845b08aa1aec0fb84330f560d744338b970f662eba219cbab03ee07d45a181a311d622bc474898b11ca4d8426285771bba004473381f316c200042cd86990d4616340ea843301b916360f981f5031a18c40fb8b610d661b1404f80a30a8e2e9a262c00103ea07cc6ee80111756399c0c5818d03ee2d845a18b771cfe1b0435981f90d763a342dd8ba90c9e163c0d188ed13fa2ec431b8bad0b1a02840518e79171e2e9c13584c501312ec640b882f175e247e1f888508b1b2eac0fb81f516862ddc6ee80110d821aec2dd8ba90c9e068c9528e8d1cfe163400081f31cce062c1d7818d0c022d846e880091bc207a431a8e97175a028406c891f0cfe253a5d6c1f303ea00046ee80111756399c0c68635031607dc5b086b303f2113471d80c7018a15045d6888d1c0d2eae6ee8b7718962eaa5d6c1f703e62d8422688e511d64d8445781d50c0e) (q (ReplayFast.packedGroup 6 0x7e422a86c50d76117c6308a4115c2316c6128819033631a462e83b38eee1b3c36f86e10a261f3415e420783e607d40c780d71daa1aec22a886901c2044c359845b08be11346468c67103e0f9464b888d11161d6410383b3081610241db8c4718aa3aac3be87f10b123ccc1f4cec10c1e3af21d9c1f303f22bc42b0831303d24a8a103c1f703e62dc45278387072a31544f18c9483370b1c0fc81f30a3e0eca070c0d703e607d40c781f908aa1b1435d845f01c221a476a819b0f52081c6468c6715e2207c64b884b0ee2224c1d98c46840f117c36281f30d761154070886901ae07d40c78ed503361ea476288451d9a0fa46308a411032081c63443e983e6207440d8a4b191e081e3b78bc08337318c644881d192103860f981f5031e035c76283e908f621b407082c7109631fc3be8ec90aae210c3b6883f137226ec38c871b248622a475e8eab289212fa070c47b07d207cc0708c3f03363112070c47b07d2044c06b81f303ea063c22a86bb03ee1aa4389820711262db45268c9101c221aa44fc1111ccd224e0f98771148e065c64047e7908620fa354c47b07d2035c0f981f5031e1acc0fc84550d8a117c3d48c6318fe155c421883f0e321c6c2a586a91d55155e0f986c508be1ea42ab47758132382a23dc3e901ae07cc0fa818f0d6607e422a86c508be0534420883b0f521c6438d884318c631fc755854b08f63114354c0c504be01341608c3288f73af476281f903ea030423d84dd09c637e47028eb088f712fc946896c87d3035c0f981f5031e1b1435d845f089a147c23d86a9029a21043d48ec90e321c6c6448c930ed63af462284bd05f60fa463b46a98a3e07e40f986c508be1aa43d4884b019638fc3ba8af1014a311a3bac1f903e6115435d886b0eea029450781968eeb28fc4f746a983e6155e22a86bb149a104c64843b381960eca070c0e10f8e3144097810f1ccd11ee28f80d703e607d40c786c50d76117c42182070f523b24644883f0e323af425e852b18ee38fc1f4c519009a10ba103c8430399044e06b81f303ea063c0fc86c508be2f345ec8a2f157a044c5ed87a9032e2f7c40e8ed51076212c3b883e8822707cc0fa8bd9179a063c06b8ec50d8a1aec0898ec9040e2f7c40e87230e4a3b545e88bc7107e1c6438d8ebd0a323aac03e847b0a3e14ac2178e3e88f71acc0fc81f303ea1b145e9895d0a960fb616380c4840f07cc0fa818f01ae044c7648a2f08aa1aec434886b0c0a1d6c5f0411383ea07cc06b818f040e044c5ef43e99792032c5e983b3814a38fa089c6bb08aa21a4389886b03ea07cc51781f7166e03843e38bcb17aa04bc0898e66840f07cc0fa8bd9179a063c06b8843103a3b540e6c713107d07269a1885281c31f2444f40d781c205d406b419d978221ac41f419b8d8a117c3b887a881c3035c0f981f501c205ac5e6416993c2201a0a6c713108103860b880d783e607d40b48c61029a35b406b8419082a236c4258d0881af07d40b48bfb03e6318453686c508be05346b687a9032e11ec1f886550eb207dc5d280e11ade17ac1ca889303f22c2c06b81e90336236c33f88791412282c4d28e090aae0c1c6af87751a11066e362845f0f5207e458581f318c207a442587711a12357c183867d0aae25420ccc9d9100d065e22a86bb10d227bc435414d83ee05a45d280e11ade17ac1ca889314da07d45fd81f9161607cc63081e908aa1aec22f83130ac2065c23d886910d6066c0a683e907da06640ce8d2d198a32743e480211946081495f82bc833729b40f98c6103ea106430288da829b07242b0831312a211140cd937b0299072618981c8832f0c4c2f5839507e2065c0e4c1cd03961114305937b0765065e1f886550ac20c4c2f5839512a21aa40e488a70c0e065c10340e1912605a453681f7174a07d45fd81f9161607cc63080d70d82116c0f484550d762fbc0708391070e0e346518d3d1a5a1be44f18d6d11b6158433f891310d6205437e847b0fb6354c32a85e90fcd244e0fb8ba503ea2fec0f98c6103d21eac3e287bf1aca11ec32785e51af1224e0b48a6d03e6318406b81f508aa1aec44988951bb6236c23d84139052244a070c16908262fbc60781f7174a07d45fd81f9161607cc63080d703d2115435d845f088a4bac9cc860b26f618349a1890d1aa630546518021134e3594608886b08f61bdc32a88dd047a35b40fd85610e4a03846628063058930560b4841317de303c60a441394da07cc63081f50832104c46d89e31a792fbe0fa816917f607cc63084550d760fa41f88d2d17de11ea60ac1f7174a07d45fd81f9161607a4222860d0dfa354a306d37b0c1617a43064c118f561ef423d865510a1303e0fc8b0b061e0c4c65186f91ad92ffe0f983910dfa3082423c6c108b607cc50589ff10ee1f6c40a87ab0f7a211a5fec6c10d66116c22687eb18e220525fcc1f3149607d4204840f18a6278c46d436587220c3c010844507de182c1b24bef8f7e21aa43ac1f303ea059452589e311b607e4576856107ca1b040f48923272a385c646883b0f563f0c42889fb13fa350c4d288751b75278e36086b3089a1fb4638939493af1c6c41f484b8d8a117c3b987a8908f2144646460d8046157c0a88365832e03820b4c16906c90fbe010830f07de0542302c82917810d960f981f502e705bc5ec41678666) (ReplayFast.packedGroup 6 0x382c1f7806518122fdc22e8817103a21a4605445d81c210bc0f981f5031e035c1d9819703f20a1c04c8e0b07de0194604867317ee3b14149825d1daa166438d884101460a0c13f8c070efa38321f7c1f303ea063c06b842f03f20ecc0cb8b0516360fbc0fc84550d76205c40e8869163d0fbe0f981f5031e035c1d98197085e07e45088ec5050e026470582911d3a115435d884a834307cc0fa818f01ae3b141d98ebd032e03840fc83ef1d3a49d470581a11daa275c42187311366231492184bf00de147c0fc81f3014638fc02b80c6834307cc0fa818f01ae0fbc74e81a1085e0ecc0cb8ebd0d66116c22a86bb08be113440b886908ba1aa444687170aae11ac53c860f1d811aa63ab8d93103e36822abc1f303ea063c06b83b3032e10bc1f78e9d03421aec22a881710d2155c66b8ca704121b3a2abc1f303ea063c06b8ec5108a4a5c766445d902e1acc2268d59198229a4650875704124abc44641a181ae07cc0fa818f076610bc0cb84550d7607dc0d086a908ba2e745d98a230aae212e76a871b13ae4a5c435445d88ba00840068de48d5307e40fa81f71592041455741a181ae07cc0fa818f076607e4217819701c2399c00b86a908ba2b245828b1b0c960f94206867303411aa621781f303ea063c06b83b3032e097407081f7173a2ecc5a2840d0c96155c1f281a5077e24f4472455788aa1aec0fb8817103a21a45db445d845e07e40fb8021008637921f7c42f03e607d40c780d71d8a0ecc0cb80e11ba607e40f484550d7607dc0fd845d10d63b344eb8ed5108a1cc46ac8c0b163e2edc66b89b3136a10341f28e07250249cc7588473262607fc2f4839107dd11760fd842f03e607d40c780d70766065c22e89d71daa155c7588e0719a2335c40e8cc08aaf035c0f981f5031e11744eb8ed5085e3b141d98ebd032e155c35487310eaf1d5c40c881b1aa91aa60f981f5031e035c76283b31d7a065c22e85570e5e1e244eb86b3089a222c3548903250211cc24e876d8da6202437f46a983fe08bc302c6d310121c022abc9b3136a4a04939922b0406162c19a86d30fad117621781f303ea063c06b8ec507663af40cb81f908aa1aec0fb884310d21cc44d989b5250249cc22e8eb1245611cc0ff82030b1612741178335009604bc6f28e67004a379c564445d8e364ad2217c6bb07661b14289842f0dbe07d428c801503f2014404981f3031e035c23386cf0e2e09bc76486e50dd23b44751837b045910be0fa86c50d760ecc28c8513002a07e40288093050e07cc0c780d71d8a49d474e819708aa07dc4358ecd13ae3b544228731136a26c493989a32626399c666858b08ba04aa1d9c1f303ea063c06b84550d7611a402f871d19ea136414384dd076621ac76681f303ea063c06b8ec5107e3b544228731136a49cc4d9928103ea07dc36786d7270a3a74758931308ee399c701820287671c74103c469178107363728ed082270b9c75b86ef1d45038610383b301c2044c23486bb08aa104a089c6bb08aa038443583b3040e07cc0fa818f01ae1b140898eab032e155c30241979d7a3b140fc81f509ba37e4271809924ea381c75841139d7a3b1412e81130eb221f476881cd032e37e442541979d8a115475e81130eb221f4768825d08be10bc0cb82bc8aaf36bc522442f8d761154435882903f207d4362855701310736146828f1d3a382c0cbc0131ee5044e41486bb08aa21ac76281f903ea1b140cb8113050e0a341478e9d1c164a5c6d78098832f3af476284e3270a3ac2089cec904ba3af43628771109638fc02693fb085d0386089819707ca081c07081f303ea063c06b8ec503f20734764883f0e321c6c75e8eab0d521db439187711c7e212c026842f0a3e0fb44ae484b83e6115436286bb08be14641608c288ee314ac167895c8edb1acc0fc81f308aa1b1422f8c8d15e230d432582c100c6138404f852b0a963202354c3e503f207cc22f844d0e4a097c1478c8d15e2311c32584e1013e0bea0e6c1cd040d11eea1081a4832f081c23d8713107e11ec0f98a41032d155e95a851288f7044c0f98c610c9607e45708a410766081c07081f5031e035c76286c50d763b240ce87190e3620a475e8eab18ce0fc4391872518b6491428c852b00c613820cec4550d7606721d9c20701c2044c06b81f303ea063c0a688411d921c6438d83b318d21d8c23d8c38876707cc0fa818f01ae0384103814d1d921154420871b022607e422f844d07ca0ecc325855715e61aa417d809f09c2018c03282c1186d1aa675581f308aa117c62482cd04be3a8c61b90e70579155e3ad8ec888f73b243b08eab1d7a07e40f9845f089a0bec2ab8ae7085e01347058df908f5155e35986c50a8911ee03287de87673b240f9875b191d081e06b81f303ea063c359844d1daa081c1d9888d0813102440e881b191d10266e38c60876707cc0fa818f01ae3b547628207108a3b3407087250e46115436286bb08be0ecc23d8c611482316c6128c3910321024634447b83e6115436286bb08be207440d8a4b18ea30c46218c8f08131de43be86cf0dbe1b842898f3305790ece0f981f5031e035c76a8ec5040e211476680e10e4a1c8c0fc84550d8a1aec22f82c70812207440d8a4b15da31d46188c8f03360ecc63e4409858e07cc0fa818f01ae3b547628207108a3b3407087250e46)))) (q (q (ReplayFast.packedGroup 6 0x63c047819708aa117c06c82bd00fa137426280531d7a12f476284e700c6008c07081f91daa066c56580d3160d066e0cb845508be036415e80d703e607d40c7807d1d8a023c26e84c500a63af40268eab0d661b140a4c1d10a95034e206867301a501f601181f503f201f45828b1b02922b2203ec19708aa117c06c82bd0046035c0f981f5031e07e435d807d029721a476a80d5029605360a6881d10322c3a0a6cb0d103e2cd20a5c14d01aa035c0f981f5031e3b5435d845510d21acc226888d0296222a0a6c6c50d7611a423385128297008c06b81f303ea063c76286c103f21aec0fb814b1d9a211456a8abb199e059c73385bd02222ca20a5c45b08aa1b1435d845f089a1b8436787151d7a144c3078ec10b561f3c5fe858281ab035c0f981f5031e3b5435d845510d2008c76281f9142a2c2c596881b108a2cbc76686e1069a30044f187d080fb035403e802303f2285438c819c80fb03540a580d9011e01f40cb81f303ea063c06b8ec51d563af42608977115209940a6819b1d91053616381f903e61dc40628e3e8297008c06b81f303ea063c0cb8eab03f21b1422f814d10822cbc3d48ec90e3208fc59540d581b2023c0cb845508be0af4031802303e607d40c780d71d56038406a814a847f1f7c75e414b83f207d456288171d8a099c48a89ad02960fc4398414b83f207d4562864b03ee2aac33986c10d76069c47289930c3615dc6678e67021e044457f8b09069a16f206ac0e10ce6023c031802301ae07d40fc81f7081a052c06a8a9e829703843398817011e018c01180d703e607d40c7814b1d7a1c64420823f0c960f940d3861d1326239211fcebd08d210343398817047e18744cb88b303a508fe0fc81f508aa1aec324841315a9052e0cb845508be036415e802301ae07cc0fa818f08b607e436286bb089a12ec2898149047e052c32486450c062b545668ec10b5621aa11fc1f903ea115435d83e707c62b54560834d10d5052e0a480e10ce60384206802301ae07cc0fa818f032e3aac7628dd30d6607e40f486c508be11340a59361047e1ea47648ad30ee21f7c3c5878d03ae2b5c4a68ac3111e177c3f88ace847f07cc0fa818f01ae3b140cb8eab03a31d640d4c14d033721f411f8ed08297035c0e980e0829303842068673011e018c06b80d481b3023c031802301ae07d407081f915ea2be455f840d0ce6035632580d387ca4d92047c02301ae07cc0fa818f032e3aac76281f908aa1b1435d845f1c160b04147808f0a3237e457b408f83e607d40c780d70046065c22f845505823b147558e0b051e07e457a8af9011e205c55f83e50c960384339840d097618744cb89430779023e0fc84550d7621a476a881d15f5008e06b81f303ea063c0cb80e11d8a008c26e808f1d7a035402980d31c16379427588d71d61035626e81f903ea115435d845f089a136426a87190e2a21a476a8d2f0b1a3aac76281f903ea115422f8e0b0582019c147883d17d220645f540d380a6016470580d11c7d023e26e8ec51d5607e40fa845508be12ec2718df91d62026400a8287057a0254371804d091a38fc0508265122e25840268e3f0146127475b849b0b8a4d9a011c1f303ea063c06b8ec5032e3aac07081f90d8a1aec0118287051a0a3c74e8e0b00260264049804d00a638fc75e92b90142028c10b84bf12de241c121822f03e607dc6fd8ea28047035c0f981f5031e065c75580e11d8a1b1435d80d300463af428c866d00c638fc0268eab0cda38fc0fc81f3011e13044bb88a907da0992047ceab01aa19b4339808f0e5d03564d989b5248622a425f819b04c9023e30388cd26c20742011c1f303ea063c06b8ec5032e3aac0708dd303f207a422a845f09760354160806309523ac40a58de5004619cc0478e3f01420364132891d122a4a044d6847708e64ec4398864d0bc21862047c4bb013e068475b8d2712b248a44d082630e621cbc0a48607114e265a011c0d703e607d40c7814b1bca3b140fc819708be115406a82c109523ac40698063011e3aac07086c10d8a008c75b81a90972349c602895913421cc4397865509c20f946a9402383ea07dc0508265123a4a0423b84730b16008c0968b4d0216399a0a5c19708be115406a82c1057a034c04781f903ee095402140d588d2034c0f981f5031e035c07086c50d76052c28e83b301aa10bc1f78e3f01461324661442f83ee2dec007847d1bca008c65f43b38296382c0fb8b8707660fbc007847d1bca008c66443ef80b21da21d9c4691c7e03440518de519ba003c264414b83f207d403184a900a6024c0048eb10d821b140d484b9029503560708673081a12ec0f981f5031e035c76281971d56035471f81d511e626540a481a1252209920d0c05903f207cc1f641498c92207430e40d581ae07cc0fa818f032e3aac0708ec50142099448a89ad0e62207406a87191da903560f981f5031e1f9c76a40d381ae07cc0fa818f032e3aac0708dd303d2115422f81f70342382c1608be716fe3344660864b0ce610341f283b31d7a0fbc40b8a070c3a38fc4cb899501a603544778e09129e05240d243ef88aa1aec4348ed5103a335a1d9c66d03aa23cc95281050349068675581f903ea115422f8099057a131402680531c7e19b475e4197834210bc0f981f5031e035c1d9819703f2115435d82870132) (q (ReplayFast.packedGroup 6 0x1b0435d846708d63ac42dc84e501ae29da0a6c0690ce2008a089c02300d211a433840e180461c3441f870d0e921b3a06bc45b08aa117c226858b0b1e161c760406983e607d40c7806901c23a8a034c02303e607d40c780691d561acc22680d71116044c17380d2822707cc0fa818f1d9207cc0fa818f01ae0732070c0d703e607d40c786ed1da1035e0f981f5031e01a475580e10226035a070c1f303ea063c0708e3f03e607d40c780691d56008c3888ec9106a1ba475140e1889a035c22f809f1bd20bf206bc1f303ea063c01180691d561c4476a845b08aa117c22687cd050a3af402b8e3f01ae3b24706852b01c2183c760810f8baa1622070c1f903e631f459180a11a29035e0f981f5031e01a475580230e220a14002819c80d307cc0fa818f01ae043c07080688297222c06940e183f207cc0028a4b14ba285406280e080d30674034410f80d207cc0fa818f1daa008c0a6814881c3028471f40d38e161e643c0406981ae07cc0fa818f1daa1acc22a86bb089a2234069806910ce038408782e5103e052a087cec90d6607e40f9810e82970b9440e8d28821f1b141678e3f019606842a240e183e607d40c78ec9039a07cc0fa818f1d9a07cc0fa818f1d92043c0708d20821f07cc0fa818f1d92043c1678e64821f07cc0fa818f1d9221c44398dd303d207dc08782e518c22e946b88307059a21240eb8ea306f634f2087c1f303ea063c764881b1a3e03861668de91d45035e12e81f303ea063c76a84550d76117c22680e101a601a4433810f0296207c0d48ec905f621bc04f80d68353115435d80e100d2219c08781f303ea063c76a80d30296207c40d8a95033b052401140d781ae3b420a5c3b1076e07cc0fa818f04ba008c360845b03d207dc0a58ed1102a067440e8bbf1b860e540d487590f323704189934483531b94764419d83e607d40c7802303ee2f0c6e58395153a117c226819b03ee2f0c6e981e9043a0ccc1138cad00420c3c4a5414b8046052c6f48a9d08be11340cd414b8046117c226881d152e052a0cdc14905ed043e0f981f5031e3b5412e802308be1134087814b1da21b940a48ec8832f15044a0414b8292065a087c1f303ea063c0a68a6c81c30974359845f089a222c0708de905e90386359844d111a1df40708779257a008a070c1f903e6052a06bc7db04ba07cc0fa818f1daa115435d845f089a07dc436806910ce035c1db881b177a323433f81d511ea23dc49b8a09254e1d6417b821d06f635241c3836281af07cc3ed845f089a318420c867f03aa23dc50492a70eb2065a047c3130f2501a604780230db2034c0f981f5031e038453680d70d9e1cd439b80691989038604780230db2034c12e81f303ea063c76a845503ee0ec4087881b01c21c2c3678a2b14722a54198834f12f2399c0888a8881c309741d881f303ea063c087881b00461b6422f844d1d9221bc0708ed110121fd41bd8ea305ee0b3452e8d1f0e661b3a087c0230db21eac0f981f5031e374c390845508be07dc5df8a9718321b3c0cd8dc50caa26ac42a810f13fa34dc476834d034e018c03282bb19ed066e01181f303ea063c0fc87390e76365404c883d1c1503860f981f5031e3b2406b86b30d8a206c4378ed101c21b3c2348a910a8a1d8454040e183e607d40c78ec90046066c070825f0ec633cc39d8dbe833707cc0fa818f00461c3c75e81f90982130c26e87611b7e304c39d80670ee9038612e845f089a25dc454826501c2065e6f482f681c30a1c01181f303ea063c0fc8d1f17e61ce4032877481af008c0f981f5031e35cc6b68a6d0d9e1c3c3858ebd1d921d8c3b0927e811f008c36c825d03e607d40c78ed508b6115422f844d25de3a8c06b80e110320534367870f0e163af476482f70c1e0b34685808f1d81053622d845508be1134234846b07d1052e00280c681c329bca1d8ea304ba117c2268ec905ee105a06bc1f303ea063c76a80230db2116c22a845f089a035c0f981f5031e3b5440e881f25de008c22a846b011e03840a4c70b25790386751825d08be113476482f7059a34a206cc70f00a6141426c4069850e07e40fa80991c1601a40328bf681a7008c22a86bb03e607d40c78ed503f2034c0a688670db2116c22f844d011e035e760860f1d7a0356234870f0d9d034e0f981f5031e3b540fc84550d7607dc5688ab716162cbc40d8b2d10ce0cc44bc834f113e2c9a047c33112f2161a03ec5ab0b0d008e0f981f5031e07e422a86bb01ae3b140cb8eab0046023c03e8287051a026474e814b0d8a07d404781f900fa0a1c0f9818f01ae3b140cb8eab051a3a74009809300a63af402686b301a605240fa807d050e023c0fc81f3031e035c76281971d560a3474e80130126014c75e809909ba12fc4b7927b009a38fc0118b0704be02b2069c1f303ea063c06b808f00fa0a1c0fc8ec5032e3aac1468e9d0026024c0268e3f00a63af429581a91d9101f604780630046065c07081f303ea063c06b8ec503f2115422f80d9057a01f426e84c500a63af427380d315a22c2c06a83e5081a066c0d38b2311ca19f498e40d380fa13740cb845508be036415e80d703e607d40c78ec5011e13140298ebd09c63ac468086e3000a008c359845b03f21aec22684bd01a6205c30788691d8205342d5888d1d9a211436787771649034e06b81f303ea) (ReplayFast.packedGroup 6 0x128c1eb84dd08e20a348304777884600e22a5c63f0c32152c3bad0690dde42022a5c3350d96152a3b4d06f0dde421a2a5c54b020203fc027904e8c33156c82f454b81fe4144829854b0c311d9e24a84be8eaf421c2c790808e97026c2b780928e93106c08f473f88361cfa3a1c3f703811d0626d8be319491cfe20e822c8e771aac35685c28e6f1adc35e85c28e6b21f441b4733812a100404b46c78b0a1b1c2c446f3863203e2363c6570b851b164af84768d870c7c04a46bb8f3a15ac38346a987061aa2358c65b10c51aa611586f30baa1fda34ec2b90562047a34cc4a319d6274231fcd050c7d1a5e30884c08cff0dec197467da0da19e637390648cef0ebc1984673894611d2336c6570cbe1362324c475246e130a31fc63f02c64194323c6ed211118fe0b1863e89f3014c29b84f909ad19062e685848c7f1bbc305461d8d9624c230cc9311f9518361ec83308c171bac83846078c5e105c4db84da8bd348ac4ac895f245249cc83b828d04ca08840ff45c187ae0cc22dfc5c10d6a16fa298d06b20c20a3483384e3245614c44ac887d134241cc42287308a631b24830906720d60a349158959245225c41328531181917964d189008bbf1bbc83745998b1e419c839906b0b1b183c91e455b8dde417213ac6c9211609d48414557851a49ac6d940d990fa036213ac8450f7627444e689d3250226844f5927308ee09d439382028a97128c11888aa8a63147c163878681b3014c317841701b2140c5634529853a0b6c14045238e3a3a52278c6e1155913be02f8d7489cf10746b544e180be254a010c0210c8d067e2b1819e81330c2404c44c987363752262c4fd11a512a6687822c82271c4408940238bd6008a23ec655123d117e3708b7688bb1b7c00c85b725c510de389843688b712bc4c144558bd6200a226c01119c910c60298b00885f1c2c36144198e161b1a20bc71918f5104e1eb8288881b016c65944098dda4e720ebc71d03ad035e36e80d680cb108403243ed880231ba1f4c05718950ee63488db8876b1b746f9424199a609021d9c5f113e10e362ba891886cb1b6c448436380b6148a1acc66512590c3e38e87cc861717f4a0142e78dc6502a045c66301150b963348b9884c711a44784243842e0004141423f8ad203da0ebc05f09b10756330886883a31e6438041cd8dc20d6410a41a986f206a46fa832e83530de4197833303430fcc1ae419f8d6e1af42b2848d09161b7c2de419d87822c5a0b9c6410d5618fa0b2c1531f2e22b409e416386fa0cba08bc65b10cd037618a82f481af004c15b821681331d943ca408f862e108c11382f480d324c407b406789de0d9c9c388d880cb20cc013c6871119008e1ca8804804301a40108175004201a40b58069004207cc0fa8171179900860fa802117f601a40f98172804301a4011872103e6058c70a8165011e067c013843107722fe406b85eb00ca045c70b88dd13f224d4277806902c605940f981f915da3854047819f004e10c401187210772019470b811711ba27f43068c6d13f6350c0108c210df64a840ce406580d2058c70a8165011e067c0138bf901ae17ac0f981f5081e236c2058c43076a07e457683e500461c8435981e90d8a02640ce856100ca1ac43a58c7500ce194c0d089c70c1625f44d280dd09e214a404f84bb18fa1df42a541a183f207cc57685610f2d01962b08065052e4b5c4df8796813307cc52581f915da1acc0fa844d0e861cfc3b9874518ea02644468067257e38620cfc1f903e601a40b1816515da008c0fa8899112a067464687430e8a31d404c80671b9d023e0fc81f300d2058c0b28aed0626067401181f506161ac43a0873714961b3a013c1f300d2058c0b28a4b07ca38540f481f508aa1aec01386990d3a177c2f285eb0bd2321c64280d718da2ff45ff88db1c12211c40b8e110f7a219a013c1f300d2058c0b28a4b1c2a008c39081f5011e0e1c1ca838d18a6035c62789e311b6067c08b8e171076384446e89fd13e628040d08677190e1fbc0138875033906860fc81f300d2058c0b28aed03d226942b08877033a1f6c013419f8046115435d87bf17e2219a047c1f903e601a40b1816515da0f9470a80230e4207a40fa893925d611146a1860d03520d94047819f12a2385c32987670e8606840ce419f80d2058c0b281f3184231b40118721033e1e4c37d819c833f027c0f9806902c6059435986c50eb214c42a68c7c811f07a40b183e525d606a470489ff1272350c45781f903e601a40b28aed00461c8435981f5089a067c06e869700ca019c35887670e961d1c08b819d10a6023c40b84090eb222320d4c1f903e601a40b1816515da0f94011872103ea156c2b08767033a1d0c3a381170d6201944d4419f92722544457819f01b9058e03481f302c631820d0c3130ac2239a0cec1f303ea304c0b28c88804f07cc0fa80690d66113444588db1c2a008c0fc81f70f321be437b804b034206740108027162506860f981f517ca0594610419d9bfe37f44378df6829b1c2ca1e40d780d2035c6b7411780d207cc0fa811682270a9413f40d783e607d433c4069804607cc0fa818f01ae382c034870d107e19c40fc81f5000a000c049874b0129038602984d881af01a4031811301ae1b1435d851508ce038206bc1f303ea063c0898ebd004601a45d8814d1d9a))) (q (q (ReplayFast.packedGroup 6 0xcc41cd84569873002c0a98dd6986f04ac09886630385308619783310432343410d4c198b0a005c1a5813102720cba60bc0f304ae12d40254c15830e36b216dc2eb05b5170e2e185869827006c6ce4c11a31e45c4275902c981f174c2c44a019402468487886152319280650086130c1e43ba500ca0121f52e763368b9c9817017c38e82809813196431e4c07869a1b8410a4c0586fa1fea600c5d517ff0df40a2493f9a8624fa424c05b1092062a5fecbfb22e645e42c990a897f72fec9f790ae97f7165c2c8919c97f30db41d1813c97ef0c7c04282c497e7062c5f8c42506652fbe1a2833097d319a40e14be785ca19a491a81c297cb199c0e14be3823207025ecc3d700b609f25e1c32701ed2efe1e583d911152ef62788330976f108c18d811e9767057c09e4acf8da22b3a5d2c6d10f321d443a684030cc2219a5cec5ed0e811cd63898734973303f48744b7b8cae17b4341844e96ef4b143814b27964e4b8a59ad3490fa92cbe2d78636965b139426048218c1e2082595c399073e1f42594c1ab03192c9e2488d1b0b0d2c96971848d0bda34d2591d0a701fe458a58fc18b0d12064258dd1bb05a24572589c2cb059e466a587c29104052c3612a8dec9617014c02e901a86b70d6c6c749ff8db227fa091c08d024635a20fac05103e92576234895c932b01444ca47f180be1fc2303c7190c0d068e36981a296131bbc54b4aad8da62ab24ecc01713b11ef623592be8eaf01443ab45558e361ef204cc5550131074636881d08a53014429444c58e1e1312478c05d11e1136e02e84da94d3016c53444f98e2a13e2583c00901c6011a582c05d00be43a20e3c1c703152c060d5818a8fe71b4c3f94aff88d24d5216dc2db023d20de42b883695f7147426a4af7a25e1b648994af58ae24f9a579c0511b112b5e12a800d04312b5602b828295a70cd40994ad190ae4b2a567c7990dfd07d638d81f493ff1c644ff48f18e3223c226dc71909b5156e19a855a959b24f41df4acb8bda1fda564d1610e2e46423ecd18f0e2245822aec55d094e1f643c74ac589d6469a560c56d15812b0e30784e31a7d2b0619287a8957f27b44804aad90121f3a54ec40923122a5e37486ed24152a5612a80d694f347bc374917e94df184c8fa4a6d90ae1d32534c71105520f1c1414a4f8f321c0a4ffc85713fd2936216888e93ff1f5c3e8866d13fd260e42b8983176128e642b87d6942313948184a0b8e2250f2503c4e5051634fa500c611232d27fe2fb85ba93fb1a3444649f18dd21bb48ec49e3a3261c548d547f390121fcc41487d090070cd440149e1908650c24ecc2a1268d26fe8c88713232d26ee40487d4937306cc35c49b185462ee24d5c2a3043526a640487f2934f1c6c14249a58c2a13024cbc71b252d265638b8d88930720dc210888e83eb362415181f492fb13ac23b4979893a50ba4aec7190d9d254e36891c092a31b448f649438da247da49ac6d7229124b6076811e8cf3142c33c491f851a099248cd3d9181923be477899092271b44369920291e71b4c8fd48f18c6a1362473cd4d00e11f263e4883891bb4534374912891b71e3423b48d9880620e2469c0e30129233621182f4917313a491993f9098122ce36886d3234922be368911c915b1b4c89f48ab918a240a44fc89f0db21b6c8a2489fa2861b7c8ac4899851e099a449d3a700e12246148933290ef13ac148807090eb21f44204873851e48c2437c667037d21561489312909706f41fb884988020a0a423c0431252012241ec6d1206120d662b89c8906745941489026903f108c3c04805851a466226dc63509b5200e42185308fe31b242a083e905da136c41987868fdf038c04947e7908a4df23efc6ef0dce45da3e6c4a319c51ef61ec82828f271aac35b85448f1b3d7c4ac478b8632047a3bec58f0b2243323bac5ed0b751da604980970cce07023abc29d05051d2e11788aa8cf31444227463f835604b22f4c6c907960ccc211828483f30f041fd828283530fec15e40d98c7e06a406c41f583ea07e404945df87fa0fec3a5845307fa0fec07c80928b8717b42e142479172240a0d4c1a904920d1c1bc8cd5066608b4115841d048e047a2adc22f040111c69e9908081b311c406c858b0ab6419437689db2111156e377855a8b332114412455b8b161bac4ed90708a63080c291c73104eb268447f40d98c7e11c419a80d920be419484382750da241fc82f90870d92420c915895f12b649cc4d185e904061eec0288287108a0a0c1ec908a84eb393c19a86c900a6181c368908b2106211413a87bb20ee274c146933281b318fc06c855b0da20cd43b486ef0d9219e4835906720da48ac375895f12b641c493989a30a62080c3dd8051050e211414183d920e5036623886d10c7e0cd42ad86ef20d641bc37386eb20da41c406c9073108a1eec4e889cd13a64a044f5927308ee080c26e8287051a148c830447188e21d5c2cc86ef20d116662c785de88e31b4431f84710c321dd43b483350d9604042cc9065210641fc82d84e31c7a32f41188fce8b331bbc375859920b241c42a5c37d264911c62a5863f0c321dd4080833500a6004436586c908e2419482d86e903562fb48428fcf09f208c435c877989ba32f2238c05300221b2c36486ef0dce1bac835907120b241b45f6837d035613e47e683330d72) (ReplayFast.packedGroup 6 0x7a42ae849317a615a4987878105fd157674180fd1d6909ee364827b0e2e3474381426d80a207b40f58bd70d4a09b418f89c3179208fc2b7857517a62f445ed84930eca3d8c71184e90ab921260f681eb17ae1a945e3827f063202ec07b8bd30ade15d42498bd117b639347b187270a561572279c66309e601440768085000e115c366828289e706fc490805b07ee001c3668848825707b40f881eb141e2af4003866300b601440df403583e207ac007800d001200d4017818915b2022c66f866315b62bc447d89f518a60fdc5348adf19ea145c0fe8ae50e523bb208bc13903e207ac08b800f006e00bc5748aeb15c604ac2c28270825707c40f58ae90312003c095865d0b0e0a22095c009000223ec629840107ee10140958282851307c40f586670cba2b9457681ad88de15e47a9412b8d921f5a08bc1ed03e207ac095811715d22f54524803d0512001c02d80570eae06b2144c1eb022e29246a341178256045c02892bb10de09c208bc289025613cc02d886f04e24b8c248803d022d21be235800689e70a2409584f304e204e42c24757827206fc32e858289e74b8c248849d10de2f3a144c12b027207c40f586cb126616149fe805b00a206b424e803d179e2ba40de81bf07fa0fdc202865d15be2b844eb8af115da1ecc40e8fbe835b07b40f881eb035a1adc0df8abd17aa15bc2458270835b06b49d4827184e23d4c74585971f3509c61388e7d0b263d6a138c58f0b223a4a0d6c1ed03e207ac5748bd501ee114c0de412b8da604ac0f681eb035a0a242798a2f000e07b40f58bd517a22f3c23781f1157a114c02f805100ae09c47a88e1d01ee0fec1ff84e90aea1d4c7aa44f385120ff420287d6851306b4095828909e609c449086690fad09c60f681f103d62af45178bcf17aa2f445e5803b08de001c6c78bc51dbe07f45e38271066113ce0f681eb00a213cc517800689e70e740d684f308ae1d5a279c29d01da13ca3abc331051307a40d6812b02720e74194858517ba0a240288375000e047c366875697bb07b40f58a2f179e2f545e8846f265a3abc0808f52977b0144151827c851306f46ec828891f30a6c1268216835b04ac0f681f103d606b40288007145e021c50741ad95fe07b40f585170e22045c2b785150cce1994517893313862f0c3a7411783da07c40f58a0f157a001c33381168257119c36f92e3092212745e78667000e01ec08bc05b037d03ce08b8f3711f203cc0d681171e6e07bc0f580ff020239dc754834f02560cc40bc8bbb94364c0a5a4c34d1779060e200811f063a060a2e4c31d281106b608b8f37003e06b2079c1171e6e007c07981ad8002000c07f8c4681e73d0408b8f3701e6162c2c793a91e5903ce08b8f3703de07b40f5837d1e8a06b40798b4901fe39dc2e4813b16ce049c59b45c983de07b479885c91696049c5dd4b49822e3cdc47cc153189506b608b81ed03e207ac0d68153026a056455e8bdd15d106b61be8f45022e3cdc0f781f103d62a8409d8ab50b923cc2079c37d06ea0db47a081171e6e07a45a48edb18923134098812b11f2198c0d6811f038603cc1918a9b0092219c2fa9395089e077462a41ad835a04047544c4d9e6e312e07f8e7698933d0408b81ed03d6054c09a81591cee0ce45e58c4d17bb198c2de4b4986da07b40f5892d17ba2d240a9813500762f5460985be969307bc0f6812b169216fc12a8c1297bb115c198492d863e0c8c10948f991f224b20c1c31f008501e620080790379045e0c1811717ba0d041a38c4902a6312c0938c730b0d312e0f781ed03d207c40f58b37153e10946d680e9023d312623581ef03da07ac4748dad1892054c59b4c4988d6040c0f781f103d6007c08c8aa100e6311a5eec18300164f8c0c1811718960cc420d81ed03d616bc7a08c5d0b120ecc5ee83f918c207bc0f58c63023631245ae4c63801607b40f481f103d604ac55e815b125931761988c6318ba168c0f781e903e207ac1fb811b07be2a8407785c698bb07b40f58c5c98c707ac0f6833118c3504462ecc491795312e198800b08d604ec6d6858511d250445efc1530255045e0c1846b022e0cc46e88a9b18960c442c485871d0a3d041d9886702762f760f681eb18aa046c5e58bdf0f5e2f7262ac1ef03d64b245ae4117830611ac0f781eb068e0d3c1948f4118a218cc08b8f4918aa317409381190b0a2d9c5b883b30f5a2dba62ec1ef03da07ac59b8bcd17be048440d858512ce2f8262ac18517d9314619485890b0e049c5a9c13b031d060e2358e7703060ca407e8ea91c7a2d4c2c48c510b0d2d4e1ba837d065207bc0f6862b0c4618cc7a4888b18a6315409d81350b0a2d045aa8da510362d4a62ac32903de07b40f58b3717c22f3409c881b0b0a36945ef4c5387fa2482628c13b031e30561fe8d56830739dc0c180fd1d51060e1988dd108d638f40c18c15031224846ec86630b0d313e2d38586982b076409d8c150b1106260f781ed03e207ac59b802f1579060e23581ef03da07ac00393030306062459b81390b1120660f781ed169a2d4c40c8b549897002c65a4c49866a0cbc0b183791e8a1bb477e4c479cee2fb46f5474987321d223bbc70b0f36331a2aac3990aaa1ddc9544c4590ae1c345d888390d0e195c31c4c438d9201440fc8db486ff0dbc1a0832e85df0bbc1bf4c3f865e)) (q (ReplayFast.packedGroup 6 0x3c13b42d181e6066401a81ef03e2283414b813b05a2003c005800913ea06f442586630cd20ff43648ab30b061f5c13842d1806a07bc0f88299941a001a14bc17b0cba0a564fa800684f703cc01a8199084a075c0f781f1141a05a4003800f001209e40bd8277156d09e60f386ab13e909de0f781f1154a0d8c0bc82e5155633d455d8517103a2abc3948fb083af0664212803503d2075c004826a83af05a40cc8425006a03cc0f481d704d509ce25e8f9084d7010c1cd818283af07bc0f8840119522adc006800b11f6377416281bd07da19a445a832102f22abc55d8ab904ee2aaa0b4c03503de07c40cc842501e605a491a8711050a0a0c154831503d2047c1cd839f03ae09ac5068ca9073204ec5f680431242003c045866904df1f4c2c18271156509ae05b89c30d6e30e449041d7862a07bc0f681f1153e02dc494826a82d303cc3888199006a07bc0f681e903e2075c15482ab053e1d241378169153d09be0bc884b04db5044005813082d3066421280f303ae0a7c0f482a9023e0e7c3a482a5006a07bc0f68a19167e2d44136813b00d202e400381ed03de2d1c5a586a70d4a10fc00f800b00662d0c2498e83094e3b8c19c894502d109b60f681ef0332109407981d7053e07a4154811f073600d41cf8a190556001c01981d904d72f0c38341d781e61c443908199084a00d4221843f087607bc0f681e9003e0a040eb826b016e09b450c8b3b00d229a43a4811f167e0e6c1378b3880d310940f386af00d109b605b842508ae0e7c1cd837103a20bf2135c721006a110c21f843b03de07b40f481f1003e2a7c55283f708ae1d241cd8aa904de2a8a0ebc1ef03da07c418c82d9141a2a7c0bc81e717da1aac3a14199806a03cc0f781f103d62a840cc81d70e2209b4139872103de00d40f681eb166e0fdc07981e908ae1d241cf839b16ba2d5c13c8b5904d607bc0f58b6f16ba1c8435286a1087e0d6439081ef03da07ac59b86a70d4a110c21f86690e8a070c5b688b50f2e219c4e087ab27c909e6221843f0876007c137c1fd052a09bc49242738e4207bc01a81ed03d62cdc1fb81f11542110c21f843b03d2007c03180ed010a115c3a48b5907362d7414b8b57124a07f4137c90d0479075e0f7803503da07ac59b819907ee07c455080f303d209bc33482e510d620bc1ee8b6b038607040768087010a26c418884570e92075c5ac839b16ba2d5c0fe8e9b1dce1844775426f83de00d40f681eb166e06641fb8a1b16e209cc1378b6317da35a2137c035033207ac0f78b7104e607b459b83f703e22a840f4826f16b20c7c5fb84570e9200346a5839f18aa13c43718fa91c6a13ac7ad426f89ba00d40cc81eb03de2dc4139826f03da2cdc1fb81f11542286c07981e9050e1ca41408e2d063202ec22b87490a360e7c1cd8b5d18aa3e145ab8fa904f613940fe86e1113d09ce0f781ed03d62cdc1fb81f1154207a403f80ed010e021422b874916c62d641cd8b5d04261ca45ab81fd1dd909be01a81eb03de2dc40f68b3707ee07c45508a1b01e607a4364871d0e2e09cc13c8b5916b609bc5b187291f0a3e9413d80e301da395c22b874905a20e7c1cd8c550fa208a4790427b9c5a13947aa800f09224c0ca08426f8ade021c3338518833303cc01a84f303e207ac0f78aa103da2cdc0f48b5f0ec609ec14c819905ca2dc41df871704de22345ac86af0d0e501c5b58b6d103a1c947d843bf806a07ac0f7829903da2cdc07984f303e22a840f48283022e10045fb83990dae352a0ccc29901e600d427981f103d607bc55081ed166e07a438d8283022e10045fb839f07320e6c0068d8f179607bc0f58b6f102e1a94350843f0876066214cc27b03e200d40f581ef154207a407981ed166e13cc3b18b5f0d4a1a8421f843b0e421c4491a8283022e0e7c1cc8b6f0532205c1df819996e231540cc429983d607bc5ae8b6f03e22a8405d81ed166e1a94350843f05320d665b88c5513324f944fc4299880219a45f3835910ce23ec49081930a3604c43438b2e84f707c401a81eb03de2a840f480f303da2cdc2798b5f0d4e1a94221843f16e609ec3908711246a0a0c08b8401073e0e645b78b5d1092206c334874510ce2db43d587970532201a40dc1eb03de0e7c5b783990d4a1a8421f843b16e2315440d8198909307bc0f681eb166e10043908b5f0d4210ec21a8817077e2dc441d899918e627cc0b08acc877f07bc0f681eb166e100439086a7088610ec21a86690e8a070c5b681610f2e24fc1df427b83de07ac01a8b7303d203cc0f68b3703e22a84279876316be2124141811708022fdc1cf8399073600346c7827b10722f2e334886a84f707bc0f681eb166e0b945b88c5504f521260f881eb03de2a8418c81ed166e1c6c38b826f05ca2d645b8881b1f621ca43928b6316da15bc3d44763850a09f43648711063e10045fb811f0732352a279c1ef03da07ac59b844b0846106c2138b5b050a269c5af8b730e221c5c1728b7110363ee43b5876316ca4ecc5b6427b90363efa01ac0f302a600d213bc723103a3ec2136c31f02570c641404117850a0a0c18c8401023d00d609a8139073a07b40f5801f022e17e401a8aff025600ec01e84f3145e2f5c5e78933000e016c028826d04f6212413b8bc31796157435586b70926151c5e94bc38aea2f0a5e5c1eb03da) (ReplayFast.packedGroup 6 0x7a40f881eb009a01e405a8aa101d202cc5ad825f16be0fdc3a480f2816b01e4143802100b20134000803503d60e7405a80e901d602cc01d803d08ae09dc0cc8153037a06fc1fe86630426122c0dd827308de0cf662c825f187509ce70e828b1dbd06ee62f825f1881066661e825f18b5046e146828f1c1d02d6010804d03e207ac05a8ae50cce03060a981be816b07ac0f8802100f200d4026804107ee2b8412f8add01822b9c02c8153027206fc57586630cba2ba43ab8aed0af212f47c040418d4a1a8421f843b03e207ac0de81c30206046408d86670cd22b7c5748ae515e21ca43d9838913f24b044c5833d0b3a07f42378ad900822b8a03cc021009a00d40f781f103d601e45508adb0802066203cc02100b20134000803504ba07bc0f481eb01d202d40dd84011f6e01e4a0482bb2516070c26486dd0cd2115c08f842710760d645b28b6316d62dc45af881d04e50d6601d8119043106ee01080e903de07ac5ac839d08ae06ea13bc667037e145408d848e837707ac0f78b59004201340a981bd02d30ff4198407f8dc6085a010c07f02a601fc010802f02d200d413b807301da06ec1ce845703d60cec12f8a41000d0cee0f582e48377008413b80ed00e601fc01782d107fa06ea172ca3d000d06ee010827700fe00bc03980ed03760b461ce81e903d6047c21182e4837701fc010802f04ee021c039803d080a06ec16842e5947e001a168c2d10bf21874003848d08d616ea168c1eb09160b44437827105a7292400342d18c3a1f5a13bc1bd037e114c35b80f6804305a403f839d006a09740f881eb15b609dc1698139037a06fc575844708a60fdc20283fd0cc619745708af115be2ba43ab8aed04be1ecc2bc881d15ba3e847cd802105f509de0f881eb04ee2b9403d800904f7283c0034277801207c40f5816915b601fc1ce803504f62b841fb845706522b7c16981390e862bac13b86630cba2b74574858315da0b442bc8ad9042607f477542d382a601fa168c1f103d62ba426e8041048a2b8c245846f1c960b2c781427b82d201fc01a815303d607c412e8adb04be2b74211839d027209dc229827986f20bd213bc1eb03e22bac26e8adb03d22edc0e08aef0cc61974334872715d2160c576826d8ea615e47ca416980fe00d40f881eb080205a4507819900124d320ebcf1b0596395a0ccc25d0d4210fc21d81f103d606f463981c30206046408d8aed0cd22b7c5748af10f66075c570841b07be205c0cc41d78f661a8421f843b103a066619d885080ff07bc0f881eb154201fc0b4c401010a05a435b81c280ff07c40f581ef154200d412e86a7088610fc21a869b03d2007c5ac807f16be097c5ad808f08460c6417d82f516ae1d6410e836b023e10141fe8b7116ba07f411b890d1a623a6c50289c1077621e44c08b730ee62db203fc1eb03de07c45508a1b07ee0ca4079807f00e6001a0b4c0851385045e12f8b5a81e709b40de4081810e2f9201ac1ef03e207ac07980350102017c02d805100ae045c0b48aa1033215a411f845303861aac2a3419983d607bc0f88aa117862db40008b65033203d435b856f03862d8c200840516b21d4c3938e571f0a149c7b6419983d607bc0f88aa117862db401f89291bae114c5ac8c7303862dac333866916c61d4c25e87271f0905a608b80f30102015c028805b00be000401a81ef03e210946cc81e70d561abc34486932826070ca088453080a03dc55d883b008a2adc5588aab103a4a147c884bd155d045e079808100ae014402d805f006a07bc0f681f103d62cdc54f84251b32079c5e18b550d5e1a4c5a780f7168e1d8418c87851cb63e242938f70810300d407986a7088610d434d81ef03da07c40cc8169022e286454f82790102027c07180b7017203a40758b19126609dc45a8b3d09c22d1c00780330062259c28b8b4316722d545a2876b05a624bc4958969137a14cc90e84bd169e2d343d4818707d1020613c81ed03de07c401a8117153e28640b4819901e604ec5a582d11c7a001c007800d00662d0c040827b0ade15a45a2851b03ae2d1a040c1ed03de07c454f8187078e020417285690176138468b828085cb07b40f78b4316962d1c79984930a2e388c7b68f6309d22d12168c1ef03da1aac34486950d2606445a38f3307ba0f1c43488191cc63e442938f7c84f703dc4e1831904f909e60f681ef03e200d408b8a9f1432066413c806981c603b40344279833204ec0f681ef03e200d408b8a9f143205a421280f304ee36640f38bc300d22d543498b4f063e0c640038b470ec22cec3c2800d1f4a38c41488ef084ef07b40f78b4b03e22a7c50c80b701722c6449984e1168e003c019851716862d140ebc4931c463db42748f62822f066421280f303d2075c13b827b022e002c13c81bd016e0fdc3b1411784ee075c0cc8425006a03cc0f4827b022e0fdc0de81c3186e1aac3a480e903cd09ee0cc82770276075c212803503de038c076808703ce01a4344869308d211ac5118a291456289425e857d1f0109de0eb8199006a03cc0f4817904ee045c04282830d9a001a08bc4250ec60c6405b8929000e0124366839b022d09de0cc81d703d203cc21281790ec602dc18c8009006600c45e180f70d6e23ec22881170d921c0a0ebc169033200d407981ef03e228340eb827b052e2adc168893311d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ec35b86630cd203dc13741bb83b206d60de800b186d03ce0bc80f28333045c0bec17d000d03060f7827304be2e445c7846f172502d65538aa504be2aaa040c08700d20084212803504ba07a420080b5030607a401a825d004210940348087080202d465481ef03e2047c18f8ab70d4210ec006800b011623ec15f81bd156619a4390816102f22aec555881d10a604ec4f98ab51326020205ac459057600342644087826a0082039c11b1dda0a2c7164069804204d400481ef03e201a4071804d053101a6010842503d202d4042807301da021c060811f036210140f3861d0d121a4c0a7806903de1b345118a2b143a28b451287550e5212f47c240c1806a097401080b501da03040398085001210940f78117000e05f41b882f482fb287412f8a1e822f288400340c186da115a05ac0090042109401a825d03de07a40f88a0d04d6010c552839b011e2a9c12f8aab02f2115c6cc81e7000e0c94344869300f6014c55c8785156e2ac45578765097a3e2201bc1ef170e2e045c28b7f16fa12f42498f62805f07bc12f8b9b16ea2e545d18b9f03fa06ea010c1ef005e07ac01b8021009e002450d8006806f07c40f581ef005e2a8450d8021006a097401b800d099202d45ac831f08ae066412a8036816b00dc00681eb03de00bc50d8021006a0974060930316be02d408b40c1850e00dc006803504ba13240f881eb03de00bc5508a1b004207a410983fd00822d6c12f930316bd00de010803707fa374205ac0c1011d00de01a8021005e07ac0f7825d02fa02d45ac803714364c0c01a8021005e07ac0f7825d02fa02d45ac803703e22a8450d81e916be097c5ad8041073606660cc8b6112520306060931e8333127402440b588020aea01bc1eb03de07c4550803116ae00cc5b0800b001e00040f4801f023609cc0cc81b507ee0ff45af819316ba097c0fe8b5b1cd202d405d8b6d16ca15d401b8b6716f62da40ddc4931dc500de0f881eb03de2a84237859116c63bac3188036833307bc0f581f1154200cc5b0800b11f635a40cc417d83e207ac0f7802f154200d4229831f06322d645ad825f16be05f4007800b006623ec1398d6916c206663318b6308de2d9a0bec02103d607bc5dd802f82a600ba05ac443087e32ac41a823c8083108c3c540378ade1452017c041268200dc01e803b005e0104010803504ba02d40be81bb033224b410982190dba50220ddc13903d6198c490845308020b946178c35184e015407b8bc3047e15bc6198753185630a439184931ed906660be80b5006e00f40178041004200d412e93a9027207ac0dd892108020fdc51e8c2f186a30b461280c10b0630c40cc82710af220742b785150a3a3e8402e89fe837704e4333865d036a160c0cc81ad863e0aea0ccc1eb185e309c6148c31035a30b20bec0b5006e01041ce8021006a07a40f583fd1ad20dd41948379023e378c18f8319064e30d46148c2318661d4c0b4c72303ad02d601b803d007600bc0208139073a008401a81eb050e02d41fe8c531ad2376435b8663175e160c0b482170d961b8498a930304e250540dd416983d207ac13983750652047c18c8168816b00846e88037007600bc1438213007a0104010803503d624846b486b70cc62ebc13980b5000a05f402a941502d30cf40cc846f037501e64f9893d077900de0208139073a07c40f5803715ba01e41fb8168837308dc6cf8852818305fc00340818d421a6c40e85790c3501e621181eb03e22bac0f489211ad237645db811f0cc619a45728aed15de0c54574858315e21c8c1364037808204e4010803503e207ac060808115c600dc03c40819242198c6b4849d175e0202060c40107ee2b6c12f8ae0810307ac0f88aeb124237643318ae90b060a2203cc1eb03e204e45758a0f02c21a8421d869b26062b8412f81b915b601740bf840107da2bb44908ae50cc619a4574858315e215e440e8e2b1f02186c274899313e6214a020c021009e00240dc8021073a010403c81b1006a07a40f580ed08ae047c2118e3d1482097c51f4079809e002419d4041804207c40f58085141e38f2010c1f103d6008403c80410102030400480e3018a2b6c163831508020b42060c03504ba01e40208081018207c40f581bd08022b6c51e802f000d03060f5800b02320b940dc8401063e021401d88e105761b7410c4081808201e4010803504ba07bc0f881eb14362a845ac808501d210040de92770575010603c802103de07c40f5828700820ff40408a1b1542038c5f681bc81030ff408c8be3037a199c2a7404180f20084020800901c606e2020c081008203020dcc1f103d609ea020c08100f200d43318667037e06e405a8040837f199c331808100f200d40f881eb02721d5c05a8a0f15d22bac003800f006e0a2457140b5850e07ac017803b007a084c2458273016a0b4c2378a45000d02d65218006810301e4010803503de07c40f58aa116ba03a405a8b5f04be2d6c21180bb010209dc331866716ce06fc5b1427780f207ac0f78a1b052906fe0f581ef080a2dc450d8729071227cc4fd899312f60a5426e81eb03de10145b88b650d4e1a8434d81b90cba13545b584bd103a3a1c30b859109d902060f581ef16ca07c455081e9010231cc0e1811f16c613545b586630cd20e7c25e87d318aa3e3205ac3f701e501e6010803503de) (q (ReplayFast.packedGroup 6 0x193c325857e84131c5c9c241fd846208020fbc01915fd07ce3868bc0839333540e481f3180207dc0fe41c98d821acc9b381c90bb107f678586ed1ef107de37586ef1e4907be241858683d31fd43b786fe839307cc0fb81c883af074416041c986fa04f20dfc4dd1a7d06f648b8907044906ee385942683731c34a1341b5a626165c4824199a4d24dd20c4c5b10b6a113a0c2c6d715ad060e21083de82fb197c2de41778daa1c1207dc0170dae03ea0b4c34d0dc21f5208dc4e52475045e20f8bf081f710f4678821a81e717dc40a40c18bf64e5205ec86510d618843308586817708ac18b822c816f21946c88c4f10d102d61fc83de8163223c60e868d0b1102662f985f90b09021e19180fa8103081410487d680f31b5c9a940738bda1984227406988461074199403f884a050a01bc5630a2a145c332874e806b00cc8868a6f23d500ce01791ff0c2a443a017c6110c1e4462010c02f026a00cc01081ed03e207ac55e8189145e00d40598006806b07b401081eb005e07c455e803b178a00cc5e78a2f031200d435386a5088610fc34d801f179201a44bf8073006e00fa039ca2f013e129c4b58c5704760b3429a803e80d307ac0f68021003e00bc0198189179e1a9c352896500e601a45e9407383da07ac51781f126b22af201fd35917a500ce0178021006a1a9c22181ed03e207ac00f803f00662af45e7803b17862f145ed807317a608fc05d831f17922f1c03c890d138248743cb82cf051e380203cc443087e08ec11e82cb05163802039c1f103d607b455e825d0d4e1a9403c8be1084e01cc04c921d17921d6418c82fa80f307ac0f686a70d4a110c3b0879500e7271c4a28069894e00de249803680830c643c2403f805e04d40f6802103d600bc0f88abd00762f140768bcf007e00d412e801f008208744668221179101060f681eb178a1a9c3528443087e08ec4888945092e129a01fc1ed03d600840178135006f04e45eb4033826a00ba018c6dd042d00be01a8021005e07b40f781eb166e04ec5a58031084a07c454f8a19000e00cc59d831f00ea03dc11f89290d5e15bc5a38b4303ce2d14249805d030a3d8c25e8b4c806707bc0f68021143207ac59b8035005e04ec5a58031000e07c454f8033007e15cc59c8037178603dc5a78319167a097c5a092890d2a1a4c1948b550f0a2d1c59f892d0ec207f4778403783da07bc0f88021153e00cc01f8a1903d62cdc01a802f02762d2c0188007084a09740768e3d00ee014c0f38b450d121a4c5a68b47097a394c01b8279167900de16382cb04523c42019c1ef03da008450c81eb166e00d4017813b169600c400381f1153e09745a180490646023c59e825f16824a2435786890d2603dc5a68b4700ee014c2498b45097a3d8a018c1ed03de07c454f825d0d4e1a9400f800d001200c40198bc316722d0c01b8b3b00e61b44381403797862d3c18f82bf047e1c845a38cab0926271c4a284a6805f07b40f7802103e22a7c0f58b37143202e40588b47027607645f68007169600cc5a184930ab9008604380690042109401a81ef03d200bc1cc83fd023e0ca401b831f01d201e40bb81170042109401783fd03d20e6408f8037064e03a4020831f010e01a401a81ef001a002c47d8d690cd21d4c1bc816880f3079c35581c2806f00dc043802107fa07bc0f88035065210940f48399023e084c0c180b4806f021c010806907fa32a40f781f1156e0e64350843b086a003400588fb06520d740de866915561eac0b08abb103a01e4428402f810e01a401080350d42110c21f843b03de07c400f8081006e087469880b707ee101406080f3005e28345548aa5155602d45518abb023602f40fe8297046e2adc485881d039100be06080b707ee008409d81d9005d03ce06080b707ee00dc0408087004200d40f781f1044e02d405880310331030605b840507ee114c04080371a62087404380690042109401a825d03de07c4060808f016a03dc01886af033205dc0f340c1804204ec0438069006a1a84221843f087607bc0f8801f108e0004001829704d62aa45528aab156e2a8c55d811b03fa20740dc40b7810200dc698808700d20084212803503de07a465480f3036a05dc09d8371023e091408b800f001623ec0eb86b50cc619a42c1838302fa205419380330da61c0a01bc08700d200840df81bb037e02040438069004200d40f781f107ee101409d81d9005e283405a80bd052e001c5f6800f001a27d4331858302f900be040808700d2008401a81ef016e02e405881990006003c006803113ea00cc3318667005e0a5c26a8036805f07bc01780c1171906fe040808700d20084212803504ba07bc0f8813b037e114c1fb8405119a02d407b86af03ce05dc0bd826b001a0662135cbc301ee24a411f856f09aa1d4c0398036837f008409d81bf0102021c0348425006a07bc0f48ca901e606d408f8177022e003c006800b11f635a433186690b0605f402083270ea605a60398b7916fe2e2c0b48b8882fb07bc0f88ab7154a2aac55a8ab3157601cc2bc8271103a2ec47d04117822e05f418c8213862e010a0ebc02100d2021c0798ca9010200d40f781e903e2003c006800b11f635a433186690b061f4c1388ab317062e840208033018106fe0438069004207bc0f8845908a20e7c1cd8ca9037604ec423800f0016) (ReplayFast.packedGroup 6 0x69a592c379163302ec1974b1787da123221dc01508752c4e27a833c95f7173c2784a398db228e2192c8090d921db4382832504b520de3868836817702ec1994ae98c4e1abc35589670b121c3c3458afa93fb1fdc3fa842113f902ee1f9873f01762ba2579c6d50d492bc61a3934a91bf06ac46f4aef89d60a4496c8476830316040c0812e95db016425e4aeb8b4a0cf2114c0190dc60d2c114832e94cf0254533809695d337d408f4741905e1d02573c5650ae6031a572c8090fee173c2eb833c95c71bac7fd47c38fee1f0c1974a6f8daa29ba0f7c6df0b5612240f792e295c313c42c44adf8b9a05640a14add82a604f256dc34b03912b6693884ff00a62b5e36484d695a31ea475983f712411dce3158772959b2ae40a189270fed2b2e1a78162957b0d3c1974abb9a660b020dec2cb037a4a0a55cc34b02c52ade1a58d04956b106c212818a81f32fd407c856f0ea12ace02693929563071409e85cf02bd2abe1278216955703f485f4aa9867e00e2125c6bd259d02ce12580b2954f1a24553863b02e60164061865909ad2a9e3449404954b0db41a0832a81cb01340ec80e5023e0f249de40e5809a0b8407280c480d71c440354aa3883a113a276c3f309d92a86342856306792a7e2fd881494f70c5c22c844b0e3611fa537c68b0a6529a640489bb0cc21f42527c053097908a620d821b04320e6c22740f78bee2b2a059c22908ce12cc00788d7008e15bc00380b300ee03da524c44708a60bd2522c4eb051e1cc2521c3d914470cc451183328b97161c2c2861f0b960cf2520c5a30c8128fe36f87d708ce0064198813307f24c0c5f44a3d89d6349a517c31704b6112417a4a2985160992511c399061e33d46c2803894430ca49eb4a1f86ea0f2c1954a1d802e276410c821b063a047a1adc01706b5286636686cb1431286e02d8711054a00c450cc2830502086c6a883170ed5228606884e91141283e2729246941b17546914087818a021c0664a058dde443a4ffc6ed222d27e687686eb21f127d637790e293ab1bbc88a49c380be12f24dbc4eb052214c24d8c6010b1648f24ccc4e52502490c9d2496ba50225aa4cac6012475262e4b884c28117016c9bf863306c60f7404581908ecf4a04921876708e525ee027897a93030f741f4497f89d60a4499a497b802e4ff2279c63109e616224b5d24326bd04b6a09812c89e71b24318805d09e51f2636483290f9125a62c2861f07d9259e2c484f389e6161a497c69b1b5a3002496c331162200e2494c05b264a13bc2e04925864a0e6c08f491190fa1c4c3c04367870a087c1b3490d874e096a485c3cf1082109c19941a78caa0fc40d340f7863203da482c42b111523ee2d28586919b1d3460f8750914b1bbc88848a381fa42aa44fc28f0406240c47f9243245226843ab84c090f317bc19e487587f2047a432c46b08d21a1c31b47099b761c2406f4853800a358a2a8c5512711214636587030dfe0c5c425c3a9023d21266ee88b5057d211e1fa811f07a60b0241ac5af0b0901061938040903712bc9374819901a0cf2403c81106791f4e008922c8f532e9c98a42fb8ade0bea1d5c5ff0756205206fc56101bd1e5e3d4879723820a4481d47a9a296408c147913a8f2f0a3414590428f17158c97347738ba216223b7d0691626458a3b5c3f3083a047a247c379091d1d963cc936e8ec7167c19e47618d924e323abc28f19f6207413340878ad2021a3a4c453088e0a0c13e871705f91d1e3688a4e8e7b209c134886d058e1cf23a2c56506791d0e0ec813c8e8316043eb468f8d1e1762394c18925c51c9e37791c68e4b143c24847239b7a080a0f3c563012d00fe01f81e68d83040484746b3851640c223eca7b08f9111622288ed03491a9e0ec818a81bf0c4c06f46a5803216b429a46a18c664c946288a9a80eb00040a98c3900ea010a168c13f028a17e4168469d83b204fa34dcc010baa397c0c385888c93128c29386488cf304e461b46518c1e281a325c28b040518a637591a68c2f36c4217461182a604fa303c71310e9171e2b185bd895612322cec28b264d15e62d585348aeb11ac338443b8daa1234284843a8abb11a45f645358a6a16122aac3f3023d07260e48c208aa307245a4453583922c9a16dc1c905b514ce0e48b24831307240c44073839201ca28dc1c9176d13ce0e48b9c89e307243a044ef83921552276c1c90e9103ee0e480fa89cf072433c44d183922652263c1c915e512f60e486068953072434e419d83920672156c1c905590ad60e482b48927072458b448f839236a2241c1c9136d11fe0e48cf888c30724277444f839233c2221c1c909cd10fe0e484a88073072401c443b839218a221ac1c90b8d0f260e483c8880307242a843ed839213421dfc1c9098d0e260e4847e86e3072498743598392118219ec1c9089d047e0e4811e8677163c91d419780b2065a17dc08918d501fe00d807f0dae0b9c3a3870285cb01540ef9400825703dc4e1812a85a704fc168c39d02bd0a664559326817f1b8c05f4297801e0fba14ac60f098101e6006807885131b64568427b80b2194213cc00b07dd09de14588a51b0d09ce14589d484e3002c096426f866a09b6451896c84d71b443824245a4d64dd211fc91d13663d9c3af872e847b2114298423b85162292018c2a5006108de1ec8332845b))) (q (ReplayFast.packedGroup 6 0x47c1a0883786da0cba3d9c53f06791ec627f827a8f5f232c05647ad8f5a1ebc67387b319f91ebe3d887af19d11eb665d8cb90f5a32da405c4051795201e20f80c48fdb1c1456086fe853f1fb414f90628fdb2c6c16582cf22ed1fae30f833c804f20244d487f7084e009a3e5c79f0e011e2e34585468ea707b4327894c8e7f0c5418c87688ae3202436986050e0a15c425c46fd803216b493741e98d9207a21c3cc450041019e1c380668b6716cc59a46fb89462cf217dc71705f50b9635782e48db31c2c5d245558aaa29ba356c01715b51a760028a188ceb16dc51f4643879a2fca31cc6d711590b9e37182e68c4b1ab422040b98d2602e22ffc011167517ee3698a688be71b7450d45c78cb21e2a2aac6d50b8d14a623480a68a2b003447c451187822fba0fac01303e9142e36989ba88fb0fe423e44418cb22a82215c6951499104638b852887c3202436987cf07fe26ea1b2c7f70d1a1fd2173c3650a1e0adc06b83b50df64b1c05f801b11a20b9c6d286fb0ea50f5608f82ad049e02fa1e4c46716610ee6197812102790e561f78469000e011402980f4870b0a34481891d03fe080c133826507160c1419b840b128d0dc62f8833c86cf15bc28c851301064b8a1b0c68b0d1a1e1a1add00f01fa40721acc68b0d1a1dfa180c6ef21990b362858096853f0a7c83e403b807604f215dc5f302790a7e16690748383054c0e0417b818e150c0bd42898dde432a0f9c31d0e0506b62a084da80470e54011417b8a760cf2010c02103e503e641f86871071024620e803881031ad435e851480431b6442b87cf01021e644088aad08d61c34010883f10724f5c3438c1b149a0512010c0210102215c0488a3907f61b643e783a50642047c4088aad08d611a4210841f09da20dc07c8b490c7103e623586ab0bb20512040c85714721b643e783a5004200140bd846708d21c343a680f901020ad406b87030ad6145432c8859084220da0bdc3fb0e1a0a7c08f83d310720d6c4d340f990ae1c3436c874d0f9e2044556846708d2008451c83a501f205ec0d68703096a0a2425485150d5619644c142898db2215c3e7870d0e9a11ac51c83a5004220440bd81ad0e0612d43f5800307f6112c15d85110112139c0218555110a20e427688b0835b008442b870d0db21d343e7881108d6000c51c83a50dfa0c7496285110a16022427387eb008a15543e588b082f71c343a681110e060d6418e92c504b6139c39f888510710446233856b097103e642b870d0db21d34233846907f604440d692c501f22ce2088c4a90562139c20c86850aa903e600f875910ae1c3436c8003000a0fec39087ab102e0aec9628301062a1c0c0218781085e15944408db106e2027c062864306ce04d442789f313f64e1c6a1879114ca295452f8385043e10441b0409188ce11a451c802107f61b6442b87cf074a1c3407c874d022205ec1ad88b5040a0a2404884a90a2a0f6c42c436795321c2450b420587f60d64102809086b710ac01c4289800a0d6c15a80d71ad21084216818a812300142258421085a0aec048818a834f4e1c208836682f7119c234870d10ae20e441b83d50cb212a428a411190ae1c3436c87cf14720e9401083fb01f21d34285856b022220e41ee8b7682231c343a6856b0a1604441ac8702822310ac45a8b7681f31c3442b83210792047c41f8839110a18943d1880680431b6442b87cf14720e9438687210f56205c144874f0ada07cc23480050006119c23587eb0fda2d341dc8695085a2d1c41f88590a2a0cf431c80630bb617fc2fd880b02c21a740bd8143183a024c3cd80f9023e007c01083e11462069c5398a8d150a2a3c51689af0c9e19d42a9811108822712518ca35147628dc5188a33112a193442786750aa6508a5a3c7ed051207cc234846b169a10b438686d910ae1d3c3e78a39074a0fcc5a34b4d8e1a215c41c88370cb21a240c386388fdb1b6442b87cf05121c343a7856d03e611ac3f58a390e1a215c0a287ed10721e9427647ed884e1fb43e58799111d1fae2f88b4b106e1fac60d4b4b8cb21a0c19e4555906e2ec4442855496931a0c0a24b478f4a047a458c5ff028a1a2419e47cb8e1a215c3e58687065220e23e5c3291761008e01185eb11611db6556925b0ed919fe4bb88a912da494c9bc406586fa397c2ea80650ff502ee33f837b017513be43e818283f31c5c1cc832903f20b6c1424393846e0606277860c82cf016c1eb840d125a0a0a09cc3430692047a058c63326fe2a6c1ed93250f964fc441d84270e26059c058412f82720d3c19888350b5e0c44097839303021974a0745e38e3218bc26944c58db613f42f184c5168d20a64149384968f4a6c7c985650311110e36e9235088650a25a2c4e506752d0e3918203092e240c4c3942c93cb26ec0d1876d0b16210c24e882508ea25544f24b4193d213a4068896d117a4bca59fc3d714452cf66958d2685f70bb402b828105f60322113c3170846089c17b407f84aa12cc03f4b3b83564b7a59cc5170e8e07442b585fb0971252642b894890d3054c4344b3788d650ea597c0010af31b7c2bc4b27917a25540388477032a2ea258fc29126511ab635686b51ca121a60008044817311a405c8546827f001458f403f807e04fa417c425023d1ce6332873910d111f64178d9082470ff409141a788fa) (q (ReplayFast.packedGroup 6 0x104462185e9023d2dce248837296e3397c1be89fc96df0cd464c8cc696db1ba43779112816b29cc1a78abd03460ddc05a4b6396c62d6a5b3c33502c52d8e1b98b6313ea08ac5b38b6d16de1ba4377911122264454271833b0c020f643034b6f8da606025b6c8170dde3ae475a911121fa0a34401911516d7163c1c2d22b25020e125b4c28d10052d9e37486ef222621f43b280d30f3219c443e80ff21262d960b18e5f180a0dfc57883cf0ed6175c42882e11b610e1e368880910ae0e1c3e883cf05dd12462ea849096c728141b98575114a2d6c1158b6189c626525aec2cb16b92d7e05e8da29007138c401858b14364cf44218335034506060c0823696bb247c93493a096b71bbc8854b5781fe42325a7c01924de2b3c3a385b1279d05f6259817c963316ac0f793bf09121a0c6044ab788ce1b6c68c4aa388ce28e636d943a943f1d1c9e28ace943b49a493049a988ce1b6c95b4979885e360406948af93d6273244ec74712f219ea446c46b285521d627193e0905311ac0a447c5851a138c3e241818302001495f47c58cfe2a1426087a58b160e0e300858686f70ebc539437386e6445c37790f886e71bb437590ec86d712743fe8ace85df1c34010834302721f143d28949113a12a4962422b870608ac5a780ff156e4252115c22b169e0dec58c8b4e85bf0dcc1b5422ba1ca2d3c890822b0dca447c1bc8b4f195e2ed487f422ba23a22bc414911f169e0b7c3cc870b070603fc84a82ef04924bdc1bc811f04560d1c1958aa310ea1d3a443c2870cf503063a380c103a120a637291208ccb0ebc72f4325910e034a114c22927ed05f60079381009205640be41e988ce20245e0832502ee11241cd83a106ca1fd40f481a310522232257c46708ba16dc5e084af09564a6455683e10cca1ce419e88290bae26a203bc07710d10fde1a58a1f143904ce0ce83cb147101ee00c84670dbe0d3c53985b702660fdc94d807b000d2d560768257008520c600685508d53142c0ea81a287072d5c5a7911b16aa11ac4ed83830d5216243fd86cf0d0e20c4a0644918b121614032837d18024aac2484b5980162f7a5abd1210dd644325aad11b221a17543759120969f2d3c8774b518b9a10d44278153182d2d3e377910c8e831b7c2d5807d277e1f5c34187410cb618f25a6c37927112d261a88d4a968f168424544b18c42313a256c4b109592c5e2e293be95af152c87481c387b2397a03dc66700f6070a56ac5810ee90dc6341837090f31a0c43c4a67a3121b9c8d645cb8dde433a0efc1df018d15ce37790fc89e30a9456a44919b565032202c40517d1122e2e586270b0d1086210888c83ab0fe40ea443180a6169424585ad08622d1c53385730ad22b5c24644318b3e16942c484f108620fb4364848c891718c42798589162e10c2174c48b0922159417447b38956122229cc5390f65078e2e981e305a123ee2fa85ef0b09136630f88fa89a71694280833d09a6162226bc71509ae136429b850085a70b4c0a245f3803617ca3b1c5890b0a18ac3b146f38ade1bca5a3c59f0a012cf686490d1108a433259dc3fb05812c568ff83bb221d2bae29491f88b0716b42c145ed8bda2baa589d20d240221149044461863a4aca227ca23128e0f041e5844f08c11e8619e86d50b4a2c523a2c11f05b61e843c144ad895a0cf22f1cb130b4a178c3a2848c962713ec58944d38d061a2c26948ef91de069259cc5ab004110d619e8435181d2cd6385867b085e1e6420c82ed056a23324cac9db0baa162c4ca8588935f25dc4d74b1b84620a62555caab22011fae275878c840f1c54103478d8f1a11ca280c6270fd513de28084f706792c0608080ff21211b0607f86c095b703f486a4893912611ca501c58f140650b2560caaf023d2a86407825903a12a6614684e30a622a3c19a933f1369200e285880315592a3e2718730951b0fe43eb4a8588ee4cf44ac833524524cec1984a73869e0cc2537c91d122a2314940925300de11cc01281fe82fb4b8c0be848c90970c744254a69801a085a4b4c3cb023d1f2602c827b032e150432c8549019a078c31d466d8d920f3c1998331084e1f2480b42e98d9234942a282e912d2161a174c66d0bea0cf216cc2d905d200e43b58ad494cb1b243c08cff0d22222a52fc3210f01295652a90370dd640aa52ac6ef0dda4122526c135018928b614692fa85af0b5c1e0811e84e3054c138483d8da22c94516883c947f049c6ab4a3b82a630da51cc3c100ae28de035811e94670df43fb4a3180be259a44bc00b112d28b6377904286d704e41b54a1ba456138c96c483b866620fc41d87131b4d02f605e83ff26950f163038735078a02f233ac34f0ce9048e00083db153623c431a8123032128661a38dd0942f161c19983310322314460a49fb89e614a24f9c05d0979225e3659314912b225444b87b492271b4487948b39166244a4e2c009037d22ce59286ef116526ee364805b0bd2059a4d7c95f26bd21d620e887493070e843b5494d81124eba08ec3a3023a057a4a3c39b07420cba14cc4eb05220a64266467b8e161b4433d45058a0a09ea47cc39d07460cba465c04f160106fe23493568127024c04a8287037d22c636b86d1229522b61e5837f023d221636493d490e713a4439436ba6960cbc1b5811e90b30ccc41f833107fe0e6408f484f95e2) (ReplayFast.packedGroup 6 0x21f4389860702e320e432d886a82df1bbc31a40af859605d493d80af02de05c493f4175922e25bc0ba928284970524069842f1102092c6d88803159d252638689488c6b040484081010c6a2e145c08b8282eb05d42614b83a3ee46fc50e828d122a494c24193a1170640025c2c123020218d42418af11706004437686e90ce247f48fc800510fa23ac3cc843701a621441259306970700240a98c0316aa213a5c0c0510725101638d83d906620cd41018903080a50925b9c4670daa21ec5b94b7fa02e0cc24efc0fd217523c608091de84ff0b6c13f484b8e8e212c5674635820241048408635237e0f6472f8952880b0584300817502e205ac420883f1b3210145e6463585160b2c1308952890704040d6c0fd218d048e37781230c5e06b4234848313de05241e284db8dda4542241c1ad07731ba48a641238dde06b40919148835b0ee431a84db11e2120c4ef81ad02462df63778b738dd247e21dcc9df15da0ee40918a0495af1bbc8df49df8dde2d8c1dc8123221e24bc4ff408da62a02343d4412396c61bbc091805315ae11a407f935b2125048e3778b6302462b5c871479180324c52091cb730f22048c4ef4b7b8dd24012091c46902464c525bcc6e92385277e56b89df0dde407a4efc6ef0f222b5c4ef828b00b211a488580ff21262fb47f093a10dd2240c889928104f627bc26e92672229277e56b89de8f231bbc3c84b7784ae4e021cac0190966054c46b84f507292d8e02e8b628f231e445b9c71927091e4656b879116e62ddc02e910a96ef2d8c8854b7395ae2ddc02e8b7296ef2b5c5b18b7388d2407c82d8fe104621ba414c8b7696c711a4091800693bf290c87e479195ae2d8c02e910b00ba00045b9879102a611a45788c37066a0d3c80f91150516277c2c7933d222613ac0a491108f2301743c84b77a22205248894b7380be2d9602e90fc96c711a45f68ad708d2001c091879095af15dc56b42fb8a820bec13d4b5b89ba038256bc6ef15ad252609c879b12912b5e1dc8ad382024522563c28d04c12afe317807c952721a45f6416586fa0592346c68d158d2a46145826087731bbc1dc4a3b859609860b18e5f066a0ebc101926904c128ae2c58586877304041dc4a1d8596247a1c4c011037d084600a84ff0422038436a838909191fc638c84690fe127d642b835c87731ba41dc49df851628741014679925e471a1dcc3b923f219e4840819704f619642a0805908d2257436a86d113be03f49ad90c693bf14743ce843712a71bb48fe46798cf2290c8df467992ba0b2c0b08943051a247c48a925301fa4e8410190c720020cd457889c5001628ea1dcc4690e322f042ba895d270a226c2c589c3149e1e5c1dc920123c641144ef91c28773293c4e187971136162c25e80011a462bb40b089f512a640ec8db80fd09d642ec99e83351b5a0ee4578867893eb293c4e187970c5e08744fa83c514a927d644d858b0c5e1bb41e291e7240a277e2758a848fe31fc4367493180ae0bb46bb491b85162772489c28b09ca2a12433c00f0af10b8e01c828485af0b8c16b8332900720549ca83a5065d1e4607f90928c431e643a7438589ce1d421b9c8a9135d0ae60288930816b1884742406b89ba19ea017cb2504560dcc017838500d61e4486f90ed016a0ae23bdc3af0b310ae687d82b90daa183c23386e721ea43dc87d90f3255e43a414686650cd3099c1aac91b0b310ae636a84670dce50ec87a40b588aa2d5a035c02f21be43ac115838521f60dcc3c885770c1e05cc876806b21ee163c19d858d09ba139437390f31226407487a87990e161b6433d80ff0e9a0a1c15c908d10ce19a45a1801115a501ae86f90eb21da43ec05a806b21e61634401858b0b221b9c143829107c2142c84690f5203a0d5438b877b0822047a035c0b5101243ec3078a0b00d603fc4048a930fb642340118a2b02a60554486857080d700146e6806a816b03fc05a908c890b48ac24287ba93ab0a4480e4385805e0e1487584670daa21ec1c3d0f50dce43b21c2c02f06e6437c3c883870709229637390f4870f097456b43858aee205c7528ea1045643a41c390f70b1e0e14879867121da1b9c87a80ff0f3221f4846843716ca24423c8c02f16e643c21c3c22b0da606048748b6921e60e1c338478f97f20d72257c4670617003c003402f86161b54233802f08ff4abc5b6402f86e60c2c5bb86ef045611fc87186d508ce2db487e802f223250ec888828d01fe424c0b18e5f095e0cd41d791150406137e55f859888ff1b54233887b16d911562338bc1139616dc1f0873915590c2e5ad8b6316ee0dcc4fa822b061611543c786d31012058c72f8b7106920d0c1e592af05b6047c00287cb063a35da22ac30b0aee05cc11586d11a3211fc36884550c1e058c3778711222a163c19d8a8909ba13946d287550556407a23fc47f061708ac18584df0f1f115430789d50b1e48f445244df90122dc40b18e5f06fa2de2185c22b0aee05cc18586ef005d0c2e1858b6d02921bbc88a858f06762a2426e86d888ab1bbc88c430b8e421f6c3d58809016a2dc43ac879902922b3c0e88a9115261274117830b145611544ef8d430f221e3c18684df248111fe3688d19000a1c444048b7103a2058c72f834906860f2c16d847e96f30d2427787f496ef2dcc50245238522148c0ff4b7580a2)))) (q (q (ReplayFast.packedGroup 6 0x4bca03ac07514d12e4e42284e90e5502f66e4863307b602f441d49b18b1226c42c24b8d802615425b9c51f1acd1d1638b8744966b1b4459a45e38b3e178a269c59f09a52c6636f8b18969f11745a74431802a10c2456c3c11159216648588588e7f114c39f489f89d2227a32dc6ab0cb513c638884f095ab195c56a44918d3612425a1c6310b1128c638e8a308f1715943c5469d80061a7251fc3fd147d260e18b8982817315a405c406183f601824f2c6d313c911162c78b4283db07b42224acd86fa2b325b5c05b07912cc62cb8af5908a121254cc35d07f61d220b3d22102ce108c206465b8cb601cc2c34a79a5f60a34145883c934f188c62747618ec21e0c482877e824b015c4d340e981d20312072c12501c9254e07e802e920f1bb486747a980aa12ba331d31517010f1637690c287570eac0e842278dde254a112cc9f15ea1812030c3c512520182092d315024a1ea20bac28b09ca4cf2030c06101820f12072c7a90cc62b42030c061078a01540728467166205d20fec21d0dde29e20bac061078a039466c89e681cb03940ba83c5024607f411386ef264a0d7c54d833507b608c410088fd1206241c9218225058e1bb4323860723cd089e37791dc83fb1bbc7fe4175953203941e2812302ea1bbc80091eb04622a6c99283db066a0d7c37686e903fa23f448189072486089416391fd0c0e47e20bac1750dde0f14030822716d5023e26e808e844f015410e82270dda1ba4992837d14aa246c9054b6b8dda4c941be91c682eb1bbc5b583c5024608c454d932507b62bc419a834f06be1bb40fe88fd120e08941638b73172a05d48f94b73972a47cc43e80d296d72dcc37783c500c23fd402a8161102e2a6c113834f171a37bc8038df116d6400a5c6ca9b06822bc402a8fc9035600445c3c643170712a4559811e96e7048c3778ffe95331bbc54c91df078a018409186ef23d646fc02a82270dd2410448d91f895331bbc03083c501fe279c48d840490a71bb486944b7801601540d588d2896b162ca1944658cbe16ea113c28b07b6139425a40e580c22e2403083c5264a2a6c1cc805503b20dd44f380e51c7a038c2328227018912d65c388570c0223149ed819088cb038c1ed8055160e12dc25a81d91d66214c232931893cf0f6c54d805503b2378c1fe931892374c9454d839906ea03921e2c6ef078a1b5448d93c702462e0c01789e181fa279a48dc6ef078a2e0c5b94857923a240c48d42c58f3e0b121e2c6ef02462e4c03083c5152e215c376849123cd215e4f0846b0292215c3e286ed092248124f0c6e923861f142ba920090af1bb424891c6878b0f145c98b8300c2477c54b8b83200208c48df86e923f21c4c37691fd10fa215c8fb8a9913c228b242bcb83024600bc37491f90dda47f40308799090623ac48882e1109d0f165cd8123005e2e4c5c1806123be0f1454b91b6878b018423588e9207a007c235806110ae478c4f7814923c20274274867f23ce130430083c490af0a2c9308b8d123a245486088c524a64c4c439923123ca478445984dd0962008442b870d0b421d343d184349737018454b8123005e2e4c03080fd17362e7c23588e90f4a2e72489cb2712291e9648987a5170d2e7e5c490ba973b2e248084b9b9712120a5cac21d14f12e4e5c181230dda47ac24891f297231e7c4884b8f85c2047a5c6cffd1713002c0a98c03109e095c0748042970f2cb44b6897724a62e16454891a9707048c5c0c101005d2a5e02b839293cf1ba48fc8af3219524fe0a988de923f1754867491780224c42045c05b0115236637791ea91031bbc8de466d8dde4312045c46b0115191e37486ef23c5181e389887d13ce181a185c04f0791022e045800684971c4c43e88d902e9023e91c84be80c31bbc047812300c200bc2a58646811f1bbc0918061005e4c9454d833501820f6c494808f049646fc165816f23ed092e0308123005e24a454d932507b6023c1258713066a0c2c165816f0cda405c43e86ed240919b653980ff21910c2e389812300c200bc1ed8a9b12520c2c80b887d12521bb48e3430b94e60bbe07f90ba8497048c01783db1cbe048c0178a9b066a092c16586e902de1bb490d424b925227c20b7d26d123d023e10e86d102de21ec3cc82ef011e0ddc303843712220374590867a811f023c12542ef8e1a0bbc42b8427107105be72f8a9681834f2c31980b115364c941ed86a110760e641ae885f0179023e04780c0815f24fc1de40618dde01840b7812302c2124432340618dde02bc030816f0246058418588810cda245a5a8c335075e080493482688cdb4f1c235814915e608c410e866d0922213c37691e7240a1f1414c91c70822295248bc21d09222a72440c161092221ae37691f28617058424886ed201103be1688584815f1bbc0b780af0daa4f1c43440af824605bc18580ef01fa02ba077c12302de0c2c07e80ee80c31bbc0b780610daa4f1c579886981fa101637490ca80c303f4030812302de2204077816110d503be860839300a2404427280ef0aea4322077c29108090186091816f1102058405780b508d62fb45208061086a12d40778868815f11ac86090bb0f8a43240a490cb0a5602ba440c0fd02c24314435cdad016a054c6018b510c210c2e07e90c480ef235c259807682cb119c72f8165061518d62b3854682eb) (q (ReplayFast.packedGroup 6 0x134c8a648dd964a44b21a8c25306a108fe147823e8ef7023c30c91c90ef605947fa477ba37e137e118860f02c6397c8e28335075e137c100461985962b1a26dca31144618043bd43b989761242047c08f164a1862070c58f2479023e04784db01c24522047c08f164a0384894408f81c22f44070808f077229cc1ed93b487730ee446e913b173a4ed246ecabd06be29cc1d7834f037a1bb411791511012142c0d181d103a9122e1ec8a72886f0b2c450408f811e038424589292769023e0708b2511ba03845e880e1229e122c3898123228e2c9457886ed22a24e14475837f10fa450408f858f0f3e0404488843721c6037428f8823011e19ea411c3db16fd122e0708b2509161bb48a7915311ba454430788232282163c08d90230b1e040407f923d0676438c851914b09ba013c0d5837f0cf622c632184a89047122c07091530c1e1bb48a88b2511ba453c23386d51cbe4abca1d83af2276452c1aac3552505206e61a92ae8a0704044e1448b81c22c94281848b0dda453c8a991472276450446e91510a5222c44228e5f02c60ebc19a928326fa267c48a46499ece4a545224503964a03848a382d711b9122e8a38b3f2769038626d8b2517b6038459286ef17ae2b2c4dc40e189b62c945ed80e1164a1bbc5eb81010a96437a070c4db164a30c42458c3917b6192426987150dfa1bbc8929127226e44cc897858f108a0df40b18e5f066a0ebc3dd89cd245227ac08088990b32208c8108b0b0c0221b407087fb0a062bea324c4d30dde2d0c40d91372256163c30780ff02361924080923d214240847f1833b21be44bc005815309ba1b6431f4c3989a630c45928c3905ae30ec377881b226e44ac897860f0a4e2114261897313da19944124c3b9546134a61cc4db164a2f6a40dc6ef2265122e59284db17b6134c3778b9d15f906260c4881b0679120623587150d9e120424586bd09ea135a240c59f0902135a4c4c46b131130de29e8f32986b0dfc5ba4c338d5e159451f4c31964a2f5a617c4d311b91986235887b0e2618bc44d86610f8e1cd226dcb25125e2f5c26d912897af1bbc5eb4c2da08620f4a1d4c2b865e0de41994c29851a4322613c92f23cd309607685fe887f26d45224379866a0ebc2ab42d78e2a4e12124c43f06f2092416b466190fa19842c346f589d21bd2468c5271681232614581b48d1b149c4f445e38b4a18bc691868d0bc5143e00a850f0db22342442c8c909850f8640487cf07c202da330c7350cc22212611c6e723ad16de36a85b698431bac8ed4c1f8c2a30761dd8668982f13e45e5cbcb12cd305638a8bf0981f149c25192ec84231c54108483588ce20d25fbcbf71ff930264f493f9163d300614884eb00dd2fde80090070b063f52392c0150db61c925fac0150af12dae32f85128de31bc49cc41b7836e047a4e1cb6b005d22468f581c781fe4312054c891135d01b605481c700d9022e04589c3005d1d2e3a5857097e713945934bf188d62f0239ec6150e792fbe387846b28792fa68de8be78dd6474a265c4cb0f6614025f2c28d0e612f8e272876697c314944f44bdf8dce1bac8ec4b73a486358239ecb730e792f76375910885cb1a141724ba781c600240214b9f8906443a56cc28d0bcb17949894a99973e1c0a35acad5004d18ee36e82b50ea114fe31d80590d5e14fca0042d38d561ad42ec82d293eb2c9446e41c7832a071a1ffc3ff13e91e8656c854888f311ac23c4539889214e22e8c05b07ae17045888a988b7b11ac9b945b7802a14d42cf843b0b1218ac3d085098a1216f221dc5d10b6e10ea41ac0151a8d14e622c836d17a504be55e812f106902362359373011a14e2320c5a10c812d0e3779126829f11ac0a7408d88d618c40468ba68a7311ac318814f81ca161a046c08d03662d0c0a785cd0a712f6e377912c97af1bac89a4bd382720cba37ec4690e1e4af233ac56f08822c722dbc4ab0bd9134e3738bd301761bac8ad407b803216dc03d834f25c219d220bc4fd0db61c3c20b889b09a6000435785e28b071b7c35244d980321bf422d84ab09b20cf428085d30b052f5685080fd21bd2f4e377913093fb20244fe41a196e2058c72f880f10120682174c05305d12a3e547833297a303fc8514bcf80b612ba51bc2db146d13de27b84d6979b01745f64ba988d224bc4ed816300b249923e1c5d506fa1f0a1b7c36f17512d1e38a805309f2259c5a38500979714042d1848a979304041154ab182c60df40ec8bf9069e2ac256cd3ff16390ba627f801508620ba456c49b981fe4282032c5d500ca1622286c015009e14344dc4bc78a3e033c58e4bc5855619ea043c1d9010d232646480ac978703fc8564bbb9c7a00ba092c49302492bde145826691a72bdc37086dd2349197602686590cba234a5dbd19f0dca466a168d40d03b20b42508d3ed14212ed62cb811a975f18541dd8bac97530d0c1974ba581fa42e22d3c6d30b4e0d243eb48cf851a233a534c0fd214d26ae00989aa947f10bc4828764849b0934534443d947e10f25d1c00d0fb92e86318805d12cd17962f281ce8c1351143044b9f953e1c025a9cb5306652a3e19782c30b930d7422483de887b08642e4821a86a30d4421e4413908a2a3a0dcc3d700b62eac20985111bbd02f606093cb037202f25cec71702cd2e6e19a81c8972b27a42748f67014a) (ReplayFast.packedGroup 6 0x87438f80bf80fe0d4400d86e303920cfc1a285350b3e15442b9880316a202fc127811f022e0dd40a285d30bda1e7425586fe8ae70b5c248407f8dc601fa1a8c01b0dc6072419f83450a6a167c2d2835103ee0cf408b891f0652174c0a2447f907615cc23586d708fd2b3614d824f180d27fe19f811e90771bbc41d857293bf162c22f49078c2a492241dc87f08d61b5c95788688ae720ec2b9887f13be20ee483846b13fe1bbc41d822b18622db241dd10b1062445443f90930b2e083480f846b09ca046c23b860112b216242e192291342196c566883b075e099c1438078959b44643ab8c3516d921ce4d788c710e527fe48386ef10fe003407e86ed17a2433a470c11f056a0932157c24f180e0abc47092f50191277e37789de920f1bbc4838acd13fd30d60dd9110920f1bbc43f80fd159a241a618c6d7014d2b362ea8acc97b706ec5844bd1892216f44974bbb85c201040654705809e004c4dd83d70a2235049108bbd04fa108c08f44318d361c9a106c20d002610c4028886e8863124421887268e031c04382879d09712ea620e8b78971f0ddc5494b7f809a004c43745c38b8616225bdc3cf123d1c7e38f86ce96f3047c156824c923f0dd419944318dae247c218801303920cfc1a293c7161223ac1ea443190fe1bb437780130dae07241a2833f123e14d423586cf08620974173871f16f20f5407e8491222e0dd45494b79a19e0f5421d837711121fea48fc6d708d61b3c48f871516b92a4e1e68332923f1b5c48f93c716b9247e43f80130aa21b5c0e483350dde1bb42358b5d0376247c5494b5d80ca2c2248fc91f166312445af491f8dde1bb459890c5123e26c2598c6ef0dda124407a92131662483a55dc5970f75298e0068255157601e22f1d215242e4364439912280ff01fc2f1422584aa089403c421f94a6298c10f8a5a8bc7003412a8079096634cc470804683af003412a8079101234cc3e581d6882f15e420b85e311351a7634e91128d2317540774419885e1064348845905e91e862a0827b032e19d43d04b51a50e1f2c59d4b4985e62e3a232c01b0af10206040846495f71c5423586ce95f311ac9f94ac189c6410a4ecc0170fb9225e293852b23c5184600b8933112e1b344ec8b490c210f4602d82db07a109f614d8217062e09f24d5c6d713550f1e02d82a1078e1d22308c05709260f4614283d105010d5e92182948567005c1ab82b304350ade15b861107692abe1dd86151a7d1a9e307811a8c231c2c3cc8cc6835f3acc02a81d90d4e06bc31b86830c220b92489c4eb051e244c44c4a938922479a1b9c3731ecd28b644181708d3b4c548424031854a00c434e800690ff1b5c35647198e324fca435c4e309ca20f2423c2ad042d0496423812487a71c6c1e9887f02e11f9637491e282e305c4420477b85e6078406246918dae0ad455782f4849721f438990170496086a03bc077045213ee0308467043a1b5443d8c2e83ef0ad4560407795e601dc57d81f689bf017c5f641f789be07dc03b42d985b20a0226fc4fb09be2df228cc6e92419140e217869101a513ee104807689bf140c03bc22900ed03d6377886a80ef01dc37e86ef01ea2de45518076872b1bbc5bc40f58dde03d403b86db0333119c374943b23f103d600c807706a20e540cc84b30032119c0038153152603d43d48b80833301dc27d839500322a8c5bd846704620404374802f208a4c541458d87033242121cac30b170101de114807684b31bbc8e0407784b201dc36a86ef0dd214a48e1425980ee1bbc374825905ae480212cc4fb00ee1b5437486ef09be0e5412c44df851a006423393a111fe48a450e93730a52421212cc5292009062626f851882cb00645a8407789f6119c03d816500ee096425988d7094a1f942da818909bf15bc54942598dde47048e4903b238a46f45ae8ff480ef0964233807717d9096603d816509f61bbc39391c1239246fc8de84df1fe9059636a877b057e28b400f84b311ae12943f285b10b6a062431b856f0ada1bbc37487030dfe1e5c12c881502ca027c3d4803515f21c246794a2d8ef613ec00c86ef145a2d44820900123ee47fc8f591fb16bb13a411888450a4528b637784fb145a1e5c84181990f2e4e848014b5188ce198a3bdc4670dda1bbc5a888e916fe1dea5a8c4670fa62d423bdd1fd23ee47ac3bd908096a31bbc37684fb145a400c902908304620b2c72f8b5102c528b637784fb051a28b483f8b5d1ffd28b627d86ef0dda2ea47e79089046219945164ba989f60a3437786ed143a245492993a10ef640225bfc46702022eea46ac7850e3d062600c818886a3141c25588d481f70d441a580fb04360cac1ba82b496bf1bb4377920489f708a427d4b43975e4102585c6ef23fd2b4e37686ef211103ee1a583cd01f505f6371825502f913ee00c8467011e4dcc27d4791843a1bb45eb91508e534c5401744fb89f600bc3778ad289f7023c233879089eb0b6c3c244ad803213ec27a84ad0e512bee37183f786a20fda393c6ed0e4d29b637791fa87a30a6c1e8811e945f1bb43779212942311b450848618e362d7a33ac6bd0ce9143635b850c8b4f21842d344ff8e1a29b2218c4ff086127d65928a2e81f70d4407d42118f6208424e1c4d313e926e65d484908cbb002432e40bd88d602f232dc6b70cb518fe008863e9223))) (q (ReplayFast.packedGroup 6 0x92c1e78091055a2e441df454d82d202dc43f8a050dde120a29fc6d727ea1c4c43e80050006135480b819927d20f3c194811f25561fd4127879f0be21c0c983877e88ff1b84389847e890b0f3c242432d879e0ddc19644d580060722242c713145910c62f1904c82d3152c019c431069a00cc5668169054a301c6da833104a625a20b4c43100662b341a686e127120cc41e583c1023e2cac40981d502d111fe9318550886310c4019845f8e3a11a49f944318dde00cc05b887f078a1214218845f08fe1b5c26a846d0b7e05cc01a877d15121b3a26ac035208247ec8f58bb5218d11fe0198485086214fa22fc87f016e00cc3778485086211fc22f87171602119c9f9447f88fe2df2218c87f078a1ba437680b7043a06e41e384310e2e39d490c80ff21b910c62188d96890b21fc01983c50dde1ba405b84850a9a135401980570a220bb41f48d7707960a6c08f819900064fca2b9c0fd222d1536019887f078a121429fc6ef0dd202dc38b84d5a3f2123608086e910fe426a242c51110fe0f5c6f1447f82022db222fc717086f4e148ef44358c1e2d12218c40d053610a408f8aa906da4caa1e2c0130546014428883c50d9226ec2f4828113561cfc4ff43c580a2144415180131a8250fc38287690646047c1e593eb17790d561eb9221162220ba0cfc19f0a890c061eb805b03210b9e37686ef23cd071e38a87a1032e09ec3e48659154e14fa019c033038e21fc07f82898dd20a22019c6d70a5200ca157c6ed0b95071e01986d7016e05f637486ef15d500ce019887f02fa066e37790ba82fb03fc0be8033838e00cc173887f069a058c4294033838e00cc173835503360abc603938907360d34198841b0aa221fc18081010416427a180d389069a0cc41d7841b0aa221fc307810106021394596896d12e625544f688251086277c23b43018736004c105900c855f4e241a68331083621fc1fa83df069a0cc41d7828704ce24744628551001a004c15790191fb613940379327248a033c82b851f16390abe1a68331075e0a1c133891d24864e2420d85510026183c5618b2d060240520cdc355016e21fc86d8b8d069a02dc43f821d202613942a88001000600349c483311fae106c0cd8c070736082c84b80bf0dd2052486b419b875e404c14383f504ce491448e851f118a01bc99380cf20aa0324157819b25e90d5643f834d02c60f12173c0ff05cd0c0629c82b485cf071c05b834d02c6089a15bc6130455071e0e3803310fe0c041aa887f05ce03fc37790cd21a2183c07090c90dba1ba415b90ca8603071c019887f06020d5633680ff038d0c0643f82e701fe0c041aa86ef21a10d562c7860f02361bbc80842e790fe03fc37790c0838f02dc01981c711b202dc43f835505cd106619f8d4a86ab02dc5368013016e07ec37486ef23f224d48ff91df0b2e0adc8fb8845173612120e3c0b711b202dc585887f016e071c173c6ef218d071e05b8a6d0066071c00186d7016e1ba437791df208247e42cb84e5287611dc8fb8959051e211496a41c7816e29b40cc86d7016e1bb437791fd23be41042cb84e5247611dc01a8959082e48a44d08e5f0eae0f340fb91f683331b5c19f8253043100ce0cc80330dde21fc1774199806605f605b8ad68067006c2a8817d00661bbc0cc417d838e02dc0be41c780661bbc00d846710fe03fc86890cd1faa183c0e3901105ce48b4864905306aa0ebc3768e5f219d071e00d846710fe08740809093262a414c16580d10dd2228444290cb2192147c20c419990fe071a019c01b0aa202dc377801b08ce0664173922d0dda47fc8fb91eb23f642048fe8e5f07aa0ebc019835483331bbc05b84310dc60662218c0b70dde47ac05b817d0036119c05b900108624c548ff91f71686443a218c0b723ee410421b908087ab006c37181c9082e0cfc5c783d4841b1b045554117877648a44b889eb0e7902fe5d78ada816f21fc10680bf082e045c05b8b9d0d362c2208bc3db26fe18cc9e58d5716a502de05f8417041a21fc08b847f016d06ee1058c06816f02dc23581bb16b90dce36e88e0816f1bbc05f80b7001a3b0c1b986ed0cf10dce05f80b7001a3b0c08b86ef041a1a6c1b94351a476046c56040b7817e105c05b86ef022e083443f83510b0e117c3008431236e46f481d90bb176a4712218c0bf06a2161c311862b082e02dc22f85850dde045c106869b0b9a0cf41b98b0900aa0764573879d0a761d821a8c0bf08621bbc08b80bf041a21fc34d835106e7087437680f514aa2d7c613908905960dca1a8c14f03b22b540774117841a01fc371801b0a6a167c2a884351006072405f8417041a21fc6ab8d070dc6006c0e4833f0a6a169420b83510ec612ac246856d0e0e093c08f811706ea05021a8c01b0dc6072419f85350b3e169420b85810ba62d4c19e83cd09560d4408f447f8c6201742c38ae91aae063431885870b122e8438a805d011a04ec9c485c30e6e1afc2a684d4886b1a6c05f4417868a3742105c20b049e374408f40bf88fe006c37180bf082e072419f83450a6a167c2d2855116f6124421a811f100612ac1a8c7a7049e1c1a05fc6ef08fe02fc1a8820916d90d462bb820913c102fe1a8847f041a087405f8b6c86a31bbc23f857706a20b5c4f043518dde11fc371887f06a211aca1d886886a3083423f86e308d6) (q (ReplayFast.packedGroup 6 0x3042348247028e1bbc0e291df0c8e1bf41a991e123ca0a3450e891524a64e849898ffd2182002c08087dd2215091e060824700ee1b540be80ff0a520a22123c2d716b9030600780c10006023c03081470dde091c8ef82e70c8e03fc860861923c21b44385879902c62b2c122c335198e0a1c12242b7943206ac321811f09523092123c6ef038b1bb461341478dde41ea060c077001e1bbc06088910006023c0e2807700c2051c86390d105124e1438590c9051a287448e89152486494c14a93a109ba235c7ea4147838a000c04782470dda0054165807708ce120c07f802f16fa10dc8fe8e3d0a1a1c2c36a850906fa47dc5728146848f01dc15b9011048e0aba15bc6ed01fe41048fe8247851628ea0e2c07708e1030603b80c1038a091c49782ae848f000c0478bf50dda0b2c0a38b5d15462cc20e2c0c1059601dc001808f00c207148629011051228a45518915219226b44508cfb1faa219c59e41c581820714113c92f01e90716001808f08ce071403e822716ba05344978b5e844f1804001808f043a19fc49784c109d229520e2c6e90dda0b2c233814703060a2c5ae824515460ce49014183985a41120a3c16f066a0ce40b1920e81831bb449790888053141c3d9400f8182003c0c182e70c8e089c01482e6817f0b0c1998145038a07841ef40298dde1f9437791df00c247a48ee860f04ba0adc026816306fa397c19a82c3075e02fc07581470746032c08c8ffd0022024c11880cf0402091c01442d1857a06a41fa8330856f01848f4860f04ba40f4145816306fa397c19a82c3075e02fc44f8d3f15ee0e8c8f084dd123a2dcc59a422780c209740b1837d1cbe1f241f980bf083a0b840cfc8f9023d05ce0b9865d03be18da075c04d01c603aa0c1c00f05a103ae0c180bf02ae03aa0c1c2f3100d03ae1ef811f05c24d42065c15f124e173c3fb40bf98061d0c1ef400f8182003c05f8cd900c201dc0658297044e1bbc07f81c70809032e11380eb044e018403b846700060404065802e823b183c15b40cb83b2032a075c7a900062e02065c2d315a20b9431b40bf871a003e0078297017e0974001812300b2119c0b1837d1cbe12341a4818307be300c3fc811c817f000c091807704ba01a60b18e5f08321322007c0c1090a02fc030836f0dbe01dc12e800302c60df472f848d066a0d241d7818307be01a4601841f0ff205140af85d7001e03ac065819f005e040423380770006155c26a40eb801e03ac01e853289ab053456d802e817f336436f84670006270c43d814d091a00bc03b8003020202fa246c7a9156102fe8ab9155017e4092242c0c100ee09740018485091a01841b944c987e61722246c003005e000c03b8de0890b01dc001841888631c4c43e88228833058c72f81d907e61e3a073c46b11d201344d381d901de174c2e6833d01ce05ea1e7c055134e053c0ec862b0c820b6619e80eb02f5030616c82e701820b6410e86ef05ae2a72174c7b105d1030616c82e705b2030400184fa8183000c060802f043a33643778a9d043a1bb437780f514aa28bc5518baf24090e3600187908183336406040cd8dda1bbc80440c18006030403b8b090f5201540a781d905ca188c07785810b9a0cf40bd853b0cea2b9c1c680cd09122414364877e85b30b6424880650f862bea1a9c6d3014d0b6624882d900ca000c02c846b17da0f3a16cc49105b201641a984190c8e1c5460b44198922019400183cf824609741dac9fb06e70df454743539372124416c8003003a16f216cc05909020192168c0030dde45020f1c9db0baa043c0f182d085430dfc50c81ab17050a6e43186b11d090856370835304a60852126c2ad049a0bda0efc04f01c6150c0ef412580ae049413fc29b14f6085a092c0570e3609fc150812484ff0b6410d424384a24f72107c627186d0836259825500f2235c4a693aa838701343f741138c1e0cea05bc70d08d6509a019c71315f1000e10e8033016e1b74386800307b2144415284f102260ccc121842307360c5c16d82fc82d3047c3cd863a800702dc00183b5067e0d1400980330dba05c2001c0b70066000c584870d0dba05a49f94003806602dc38686dd0006004c1da8345067e1e641064003806602dc0e18003041d093e19f8836800702dc0018bda841f00cc05b870d0dba06643cc93e9041b07dc1e78883103e0cca0e1c6dd287605a600193e911d605a40fb417196f607da0b4c33f09920cba07cc6dd08324fa44758372816f02dc2348719006502de01980b707b203e41a6833081f300cc05b871b0a220f640b88169041a070c4478d9b01f1070e01981c3016d083638d851107b20604198833f041e09fa0b4c427046d02de01980b710fe05a41278dc90419093e0b48033012227c4127803302d221fc2a586c0865b004c423424f806605a405b887f0a962aaa0b4c033016e21fc12781691b920cb407f8101213208ac9d6909c82d300cc0488b0902d200cc048848d049d024636b93f5090a000c26a853f0332024403c424f90fe02dc019854d065a0d346e4855106624fa400983af079e14e408f824f180e0a1c133891d118a1bb4218432d869a1b5c0d1850b0bf61354196885b0f8e20b43f986a30eea047c1278c128a9b00cc2a68b09090b4fd4001819927d2092c242811e84971b5c12787cb0f3e2a7c38140918dae) (ReplayFast.packedGroup 6 0xc662a58bc885e72e6485342eb81fe429a172c05501910b4e592912485a31884658867a8297140c0a542cb852a4f848df42b78a7a0174316894085130404874427981fe08a48564261a156097607e90ec848b04045ab4223a1e2088607e90ae843f03f487841c780161f720dec0ff17da42ea0c1c3c1079628da0a4c003227601848e4412985da1fc43e4411ba55a460206cc0d920c5033607f90b881833fb45f690b0814f461c010918a8127102453340878822021a01cc41100a21c5c1bf88ad05060a1419882eb007102362948a230782017c2f4871706fe2f2c29b874480a71c5c49882ed0a82014a043c93107d20a9c4b44053885e0b143c1400f811a1bbc007809300a6018407f80a7010e097408080c1013e0b2c1c482af048a30a413040c180c2029c374846900060304008869d08d214a43e980d8814f11a40a4835310122dc2043c0ff020211a404382cb014e046c3768469043a295488b82d300ba08c45f680cc82371ba410e8a9105a1029e8088a91055d021e07f81010dd21bb42bb846900c2097410e80c102362a740de80a72412421434e8b6d058e088c110801f0b1e01640b1837d0252021c64d411b8e2a11a403086cf0236007c1188a79075e071c72f9088823711a40c1805d02362fb40e3411b97da3f3a060c00320a601a415740a788d21ba48898bcd2009014e049808d0dde003c08d80530f56052405380c0829311a41a98b08814f2d1c5ae405382361ba43768061014e47ec8ff817d23f247f43648943051a17948638053162a2d9c2ab405386fe0a340298a190356190c08f879f029228ec84041498a820b843c140a780a6052458480a70e2a13e407e8967055e2904280414980c209744dc8003076a2d7208dc11b0f560304234835316b9046e030811b23f647fc0be9041128613ac42286490442148a08dc6ed08d2018410e811b14aa2c24517920f014e0a2c42b8149077623145af866902d621da08dc25d1372046a0dec6e9208a1bf49008b130c91060e7f0827920b5046e376806100062d7438a8ba1151e0df42b982ae818323cc0be40a78dda11a4584911709e6029a049c00f011a1bbc060809301ea045c8f580ff1596431208bc49101e9024e00786ef011a03040308003022e060c08080ff005e013c08d8011157a0d3c53981ab1432106c4e788df075e162c1ce811f037a2c24517860f0b1a024c5af831912f106f6565811b80c2097414482af01d62da408d41a981c64d420c1c0c100c2087407f8183069e29cc1d7816314aa19445174183a022434442b84e506ad046e56590c8822f003c377808d0182018412e81170dda046c8ff8b7d23fa2da48fb879901d62e7c01a8b15069e2792075c14d10122b3c0e881631cbe0df4075898306ca185a08bc00f0dde023437482b72082215c46292812486087a060c0610236060c06091eb01ea07f408080ff045643140b18e5f06fe286419a83af079a155c08f91ed12a20ac43bb40c18dd21bb40c1811b00c2000c08b810101fe00bc02781a90c1e03049079209219a058c72f801106fe06ac50c8643066a0ebc08f85570126480c459831f0eed06a602786e900c228bc90690d102c6397c1bf81ab1432190c19a83af023e155c90386d109521dda060c58f01fe018412e8003043a183c2c6833b09ba06f400f81a901820abc584844d0db20ac431f890d07550306027806104ba000c060824506fe06ac458844c848b414c14481630da209120d4c04f00062d7c8648163002206ac22686c3035106f6030825d037a0b9417982af1612054c36c863e85e7097403082f3009e000c0e290530512058c30e82458f321c2c12242f38006030425b82ae85cb1ba4030825d0006033480280c102c61c2c3688799048a3f3a0dec04f0006400c0e290c8822f1bb4030800323fe47ec5be91fd037a400417291f70f32045c4a1870b210209140b1411784ba23a436580c1022e443a172c28d09c621140da8aaf143614c486384b5221d06f68fd806123fe0974001823105ca47dc4a1870b0f32045c88780c121020914198832f075e0d7c0de424580c20912060c0c100d1045e38591ff022e23fc5b7816285cb0a349d082750825060e08d806104ba060c42b88c52502490c10f91f123d603d40fe858f020203fc72c84770456431424e84dd09d6397c50c91ed079a212c33d421f8516360c6bd8b2d09ca11dc25f80712762178432285530cde042c7b4894f13364a944b2869f094e08c497d41838dd2000c10e90472082412c81f8a55208a163c307923d24760d4441e818309ba0df40b1870b0f321b6433d88cd258a087a169c28b26010b4652a8ac70305046e248811a856f11ac3d287c50305046e23586ed01ea2c243e2814924090236377800f0006023c0469149023611a4091805901fe428c5f687d3038e1ba4488411b8006023c8a3811b020203fc87190a307b6076498d8eb31196453c3008b452045046e00180ff2146046c8a78acb0f21046e001808f0202438c07f90a322a6183c2c780e10236452c81180c10f21023600186ef011e0adc04690e301fa428c4dc8790856f000c2488790854323bc2cd424788d61f4a0e2c15b03560044226809501da0b420adc2b70682056c46f40eb86fa397c55882c301d500761e7801c828f01545f640c1802201340d586430541003e001800f011e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c0e2849d065e0cd408c828709524cd40e1c4e3233104660718009038604643b441c588d62c94234918d2302119c8b98ba7160e12740e2831505c2153c8cd84dd0a4a491a0e2c0e3000a29320d8c1b1065e07141ce839b174d071620d800908ae047c1fa81c28363038c00283f303521dac403811e83530e8c1d08ba682f311a40238179005d06861fe81c282f311ac592833106660e640048221068e0dd40a98b55023d05760768096822711a40238b8081ef001421184250189011e0bc846908d62c943668167008e044c233918d000a03fc85681ab038a2b2c138837d0cbe03dc2dc4113964a11a424640eb8dd64652023c46b164a1b340b3815d02f203640478467008e45cc8ae916f0a4e03ac8ba86eb051a45ec08984c312ee22a433282668227183c2a5917c81d711ac592817908ce011c8b9800502b6120a023c46b164a1b340ae817901b2023c023800501d64604089918302b64eea089c16722be138c1468771230a044c28f87830f121cbc46d89b324864dda089c9190362162c2c88335139e42aa075c15d164a1b340b38179008e06a40d086e70dd6044c8b5854b22da183c07f80eb214e45941a780e122d1044e0bc8b2502ba036404781a10dd61b340b386e703520cd42938047000a06c407f80eb234e42c42a5834f038a46a48d284dd022503ae3668167164a1b2c002815b216e42cc192837d0a9610bc6d882c3152603ac42582d0834311ac59286cd02ce05740bc80d90a4e023c0d4833522c606c48cc81a10a2106ce235846905fe1dbc52c41b1981a0a3413641a18d9a059c002815b06fa152c0d082c3154203ac1ae41a988d62c940bc81a902c614420d4cb25065e1bac07f837d127e42da0bcc1790d9a059c00781630e4d05e60bc800f0d9a059c2358467000a11a437791bf01fe42ec0d585ff038a056c138856f16d505e619a86cd02ce003c0ae808f000a05cc26e81c50dde11ac17791be82e713dc007828702f214f423581730a4e47241018b33059505ce007817302f311a44404173850e09b425f415d808e00140d440478d9a059c2358b25000a11a41bb804708b22c4417a82f707b605cc98b8377164a1b340b3845905ea0bdc0ef8b11000a06cc0bc82d902ba2e9c4c18c3e808f0ddc3668167164a002402382f5023e0f0c0d8892d0385011e16386cd02ce11ac59284670d9600142348009062e0c6c07683150086011c04b85ff25be17f426e856b0cce144c6e6833d0e9e07741c882f906b22ffc4918331075e09a41a98511a786467a134c46708d209a41a9c00f0e4d09a606c8bc309f649f41348527123a0d4c8b744fba2be10e6375916a872315ac19e81dd09ba0b1c366816708d62c9423482e1163a147c1f6844117fe3acc1d7839108720bac93e8bc288731bbc00782ee87232edc377800f237d0dde2118a9284eb1cb413a820282a30e4499c81510872243a06cc5730b92418c06c90670a6241a42e590510a2214dc2c784fb20e6183c353833b20ca402c26e86eb20e21b9c55c837f20da023c2e1867b06ee12a227dc53120d2040482c854b09f515ce29890690ae614c483480d920ce1724831906b0a2214dc080905901c2183c839892920c22a6c19a83db0c02163c9fb89f7011e05d480545118a6241a407f85bd20a1036606c86fd20d5036628890710bae418c29890690b1a14dc06c858f2502178c4be900a8bc7172c1c490508baf419437386d50a5241b22e5c53101fe41a22e4c5c909f614c483490650452023c72f8163075e0cd4080905907ae4184373855720da2a8c83545c98a6215cc83445c3865e0cd4832853120d2183c19d84dd01c241ac3738445110e41b22decacb09f516362989069159615ce07f905081b3036438a867c81b314c483485370dfa41ac2c7846d08d21b3c9f980d9011e402c42b8aef20c2211452190728abb1bf43698a73069e2574354454d925e15322a9c11f16562f4a2a6cb2515a614c22a1c5ab277e01f425587cf0cb621e229fc5c10e820cc229ec6ef20ed14de84385338dde2c948374531a0ca24bc305450d964a143427b853120a24f2c07e90588a1b1754286453189ee14c457990628a63143427b8531141a419a298c4f70a1a11ac3388b6120d5144637590648a1b13dc27dc60b20c913de0018061011d13d62c5802117f913c60a4915e89c31b4416844d581fa43ea264c5cd02aa00fa110c101044112de5ab90f0896b04048b94493833a42ca127cb7b049e0ad2200c05508020c7c9a8406d91fa240c93d88c500d912368ca86eb22fd12161d183a70431120e07f90a888e3005c9ef44018a9236349a842a98006018454b808e83070f041a38330828711240a14157830604aa0a1c36d02ae050c69d813c850b03fc8d0412b85060a1415482da8097017c1078a2312ce113c1e0812b0d7a14dc26b84010ade15b4025892f02ae2efc27a412b80be259c0958501089e23ec04c804a828317341b68140886f0db45fc832e883f200c35d419d81fe466a099c05702520bb42a0820f0192138409984f706da2b7a099c19d02660aa4249830e833b302c0ce8cf4883b017c2ae44059fa203fc7f543cf82023f721dad183052240aa1d5c1012339048e001812280e701cc39b858680e7161c2c4873b00e50d7e5bd884e86af03f487e4353a50222721a8c4dd099d06f60808b650379) (q (ReplayFast.packedGroup 6 0x3dc8d58151105246720a8c14302a21bf401f415181fe42d408090f702a245e407b91ab02861c2c39080c522d21bac8d88b8f0a96397c1bf88b3143246cc1d7811f05a2183c50382b120690546233814301ee28e48d541438286461a0a2c30508160f8c1c5894a828703148b491a50dd6010c8d841418cfe130a07bc6e7230d03ae00482b8818b461c06290f707ae1bac72f91b0818b461c08080fd233a031485a40e380361b8c02d83d7037209f41aa40dda3621bac8c340db81b60f1204cca2307820f2c38e805f12ce2e8423482b909f2104417d8501023e36b404c814081b70d2c4d540c5937202e637591b0814712ec05190f70c62043c5d091b10dca278a051c0fd09b242d2042c833051a1aca01fc03f01b9011649882ed080100fe01f804522e100fe01f912b22fe021406d8101045602e407f90ad0186028a05cc03f225645fc042810104560f5c5398bc2814745841bd803f225611b4816834f051609dc051822f017100fe01f918d018a464c07f80e2818b0374062917e81c7022485640c5808a45c43d580c5010b038c042918c81c7038c143810101b608ac061902d05160a448b087d91b2d030e0048e3c810b021407186e7232220a48c7828d05224584061902c81c7038c19a86eb02c64652071d1930406240c480928113461b9c8c880e30da22cdc8c6858f1cb20dac3dc40e38dd646548c980e30b16163c4ed918c81c7463c10186e723221bac8ca8901134623fc9148903130e464c39187bb092e210c4229197137e21f439a88390c020ebc2bf918d10c2099c8b04085a15a1bac042919481bb00fc8c640db9fd2128c06286eb232a03fc856810104560df472f816306fe0c645658b8f244228641d783352326047c8b085570b1e463c39186d10dce0a1c3bb9190818b44ac5e186eb15724652022d17f0dce4e1436a846723222b24a1d8045231d030e37386eb232200e48ca40b981724644373917e81731e64302848c814740b41339171231e30444898a6f00163fa204bc28f11b611dc4ac88c124524bcc99382651132036c6dd840b1ab501168bf80eb008a463413c80432255022600b8550810b124407f918c80cf004c02781ab069625ec10c88df04360e9c15683cd156a0caa01fd17f0dd600fa022d17f0daa03ac022869b0455011607e86a52159010e0b183791cbd00fe2489194807b0024474403b83864632004c00900c6007c365846708d62c9402381fb000600ec128848508e2353c1218d4b0086021404485bf17fa0e9451a8a2714ee294c54586530bd604140a8403b8d96011c0d880b90d961b3402384c700062c94234801f080e025c06c803b03b607942148425085a00f47cb803f0f0e044c0d98a59150e298453f82eb0fd20b3c8d6403d81b211ac36684691b6e04dc34787870bb617c40898a83150e298451287e100cd00ee05c846b0186028c0228047000611ac59280b9012e036436586cd098e119c234800906ea051401d813d15ba0aec10b803d0bb2022435585bb066603743c380ed022629c453a846f14f9028e05c80971b6e0dd40a24045808e000c2358b250172025c06c80050d9a11a402281450846109c20d80a305fe1e042b385470d0a031452e8a4b01422852051c6cd08d21e1c07140458172002405181590bde0112051cdb7008e000c2358b2501b2001436684691836176434180a3018a03741b080e38226296450980a1148d031642081931401028e5408a4b0146285204bc0e303c203dc0a282bb012d02e6002817901c602e43bd80470d9600241568b790342086a05cc17901c6011c3658005028602e4062815d03c2069a05cc46902f2050c3c980e30d961b3402384c7164a002405c81a901ee05141f68255160d06a636586cd008e131c592824c8287038c36586cd008e131c002924f018e050c21481a785662de20bcc46902f20bfc59286cb0d9a011c26382f9000603640898a590fb607ec00f8255065a29441c08305047229840d3890882f3011c3658179035206c612a832c83531b34234838111121fec3c3878106c218d20bcce5f01bb1b2c3668047098e2c945248ba88187109c061814502b2306a061c42d084e04f201fc00508d200242a3803f0d6e15a42b180950e66070205cc00508d210a405c80c30d2603740f3854682bb11a417f80e30f26001406286930a8a158c9a88b0282872c94002800901c6493c063842905ee2c7439f4131800a2ca208cc4632309044e089917f0a564612089c52f0a4e4642076c2f908d20bfc06c846722e20a7c44b8a588137134c894409788d6001406381450d161762023c047012e050c1b681a9065d025e00286cd01360ccc1988375012e0b8c141409788d2011c017810101da025a04dc097001e011c235809b02262b5a076c00f08d62b5a04dc0050d9a00241e583c1023e03b414e87690502054c109409788d2011c0178b250232023c06c8143020211ac592846708d200248b99181231a149c1108153180605744b6925312aa025c9238477093a162c9c0855b0261025e2358b2508d246342339173000a002426e84e3233212a404b809b01da06da0aec153180611ac5928469231a4604293846722e6001400484c3097e21d450084dd2332213c254815c823311a4023802f020205e40d8845908a6112c023846b164a119c002846922e6463446e8257174e) (ReplayFast.packedGroup 6 0x2a9408f404180822c9403381ab009e03b40788111066a0d041a3834f071200fc007864302b644f48dc91cb23a2047c7fb858f012a08c43bc411187122c940208159007d03c603b84c5007d03b69618041164a019c0d5804f071200fc0078a190c8644f48e691b9239601840ac91d5066a0d041a7811f23a202543f3858f06a102b637791c48083010405688df0356013c50c8643065e0e7408f4041809e004443784bb028602b44e780950cbe137422c844b11be17e42c58a9b02ba2c940d5804f00220f249ad815102621804220863710ca1abc28984a90bfe2acc020923b01d902b60d5804f06820d1c321811f012a03c40aa81ab009e02b40c681d906820d3c0788121097602b49db804f035606344fb83470896004409b80c303ba4d6c27386cd0d96044408c86b70a8e04d43cf88510f0504d621087ed180a205208cc1110d96139c19e83670ada07cc96f40ad89ba12ec48b80f10c02110409a866b0d121a1c465832902e612ec48b8143164a057419a8067035600440b08cd9011e13044b7896d24f6494c0568c9925bd02b606c84bb019e010408980ab015a10540e9811911ea23dc375893714121b9c1b492a71a8905ce25d80f1122e04d434386af08821964300844b09ba050c592815d069e001c1a081ab0022144c25485ff1566033c02080d9022613044b7927b015a0a7c19d876e826b196431b8135264903c61a383410356013c31f81730b46190c08f809501e2139c6d5862b031903c61a38341009e06ac0b98643023e025426e80110c7e16a42d6847908d6162c592815d066a12ec033851301e24b7c14387d301b2023c99e915d22ea45bc33f93e082e718fc25d804f02ea05cc0048bec82eb050c1a3834100ce06ac027865f089a025432184a9057905ce31f8347068212ec0d5804f002205cc9618b87069e0d1c1a081ab009e16e432186bd023e144c04a41738c7e0d3c0b9830b0b7105ce25d863f068e0d040d5804f00221af42d885f70bea1ae42898643095205cc08f415d897606ac0278077122e2864321815906820d3c08f809502ba18fc32f85b90d7a17dc2fa8513095205ce2ff8323064e1c1a0aec917001e12ec0a18159002206ac50c804f0c860d0408f815d156613dc2ff8327012a030c37981730cb2189431b86870f0a0e520b9c15d0186286402781ab0c860d0408f85ff01e20044007814315660c9c04a86f3031a07742a3935b0d9a1e0c1ca415d9432013c0d586430682047c04a84dd066a050c03382b1026a4c940b9865902b905ce26e804f035601dc0a180670a261abc31b815d831a0764047817326b504d61948135119502560d5804f0022025418f844c82b3013c0d58077028605440c689cf0cae237c2fc85b9001e2b2c3934151865e04d446f4143835624a41eb830111961a2431b86570cb2273c2268347053a0d5207dc9db00ca2f4424884870a5101d68b180070b1e11dc0a186eb0dce257c169916b22ce49cc07d9165020243a472f816307b601d207dc6e722ce1bac8b5846d0e4203ea0a1d1630dd645ac55c82ea81f745948ae9163000e03ec01f810101c243a4307843122d903ee8b182eb22be11a48ae9163000e163c8b2810121d22c142188bed02c645b47f283350d321f9a06ed243118a13a49798bc713d10306145832f06660cd41d7823b0405028e8c286e500ca462203ac70b0f321b445b7402b805615f403a858f08ee256c4d1889502c2040c051800b0fba00fc353860301ba03048af916d0dd6152c8b540dd811e2e2489b40c188ee257c9398959245223041458af71b0e05d45148071060a0e2c19b840b03d9028e0b080c10dd6028a060c58f08ee256c4d18895130a257c9398959245223047f3915f22520a2c57b8d8704060994038823504660cdc205822d03d9028e300858f08ee256c4d1895911824a0406e83350f721ff4051854b16e203dc30787e7007e11a402e81970dfa036404791650b3a030207bd16d10ae44da051c0a322d644d40ba803e81bb058c54d80a3236a183c01f40758b1e005c55c8b0d00ea46247f8916b0dce025c8d380b98dae03ea015c58f08ee256c4d1895911820cec501803f0b8a11a402e8bed00560cd43dc87fd0fc60d2c51980a2805711a402e8bed08ee256446080630056058c05184090dd61e847f3915f2252167406c40a380c646247f8916b17ae1b9c14591ad264e1e8406c402b88d201745f6847712ae22dc00b83ef01b201d455c91891fe2125c068802b045e37b203ac0170dca1bac7f3915f012e1b5c07d9182800f050c8998007233a03fc85a8ab901b9001e03a800721ee050c89980fd0d5a42d203ac1430dae44ca003d18708d6028c8bc8143226603dc8d580b91fde00347618e3d0fba03640039035007e139429393e112da1b5c12a8079117a01d41438071216a042c48c8829234902e68c3846b028644cc00f815101b24c540ec80170d2202e20a8c0f7235605444fd803e82a3461c0519179028603dc8d58c0f234a234c59b40a3828644cc062916908ce006c0a891a502b243dc0ae80a3230e00fc0bc8fef034240d498a88d101b106860ae815921ee461c2db80b882f3056487b80c3018a050c03f913282bb46740a1913301fe08a485a415982b200fc05183aa82b30eac25d9187092202e20a8c14322661b8c23380f7287646aa0a1d1870286))) (q (ReplayFast.packedGroup 6 0x36e145925304e62fca060c041255902c68c080a3820243b402093ba8103020405891830a0a028a058c46b0fa642ac0408aed231603048b78087013230548af8ad9000d021e0328092810300fc0409187092214e4058915f010e024a060c02905d2001c040803e816302048c3802922de1f148c1846b016205348c240b1897612443ac8092810300f425d87ab00e6457c040804119b212440ec916f231203bc21b87c50b9a174c5d9918309ce0dd4254867b27350206123826080e7001c06d912900e6014425d81fb010202c409090ed092246243729185082207e419983cb023e0d0445140b180821742040c33107820cbc20d84bb09220db48c4811f0dca10448c2407388d601cc19c87d3215501ce0398cd922dd01ce02883932316091c85584bb0b2e2bd48c1849110524e6c8c4404f86fa030201bc9a91252054401b83db27ee2c940208a9b066a24a45b1803f009e449c8ae90290c96240c47f9243245228a4163916f0fbe1bac303917a809f01cc01b86a107b64fdc592931b000e2d8c01f804f15e2010454d932507320cd4494870d09ca21ac813902f2042163c058884326fa274c0409273024e080c14386cf0ea229ac28d825f14b502c6386883f1072044c3a6842706420efa040c0370d420f6c9fb8b252636001c0208b63007e01cc272902f204221ac0278a9b066a1c344e889d3250249cc72c82010406127411782870d9e1d543a8813f04d621743d1881914a901ce01b86a107b64fdc59280412636001c4948b63007e2a6c19a870d01021b440394081964a449c8ae90290c960a2c48188ff118a490c914806f097e28a4067851f014a0b1c1729062809f00dc35083db27ee2c9498d804115360cd44948b630e1a13743688151007e001c039912722ba40a4325828b009e240c30088c51082242c0388195016101ce592892916c600fc54d833507b6013c3008841107e242c0588843032a01cc46e8081205d054640b800f01af1bbc0a4408180e6458c14593b910ad01ce2c784cf26f9013e59284c112da494c02780730c9640bc19d902880e72c9446e833b224d013e8b1833b22b900de368870d00e62a6c992839912522d8c1ed803701ae0ffc41c8427009e044c1fd83bf06420d7427f80810041044e3aa874f0ada3442027d3250e1a0f6c54d8399006e0ffc41c84270a9628840618a9b264a0e64254804f0e1a246c4a492630bbe0d7201bc1510e1a01cc6e485bf27d22a6c992839912522d8c1ed92dd16f6093c4f3811f006e0c5c9318216806f000c06c84f5006e0bfc0898d1319b635743b7825f05d500de08f870d02d21e6c01b806682a34fa454d93250732004c0b840d78e1a2a6c992839907b62ec4420883f1216216442e885f06ba1b7415a80b11242013c00980d70326249418b8323059a397c34a8b630856019c48d854681630f6c0c8818f000a1a5443d8e5f111d01ce1ed80b10c6601cc41f4143842a0f340dd855081f742ac07d813d8dd642da098c6e7216504861fd83f30e9101f601f800f237900a601485ab069201f440b812111f61b7c2c285f10f9e122439c92b48243048401483430b56161c23288670b06057c0988143066604f40c38952828700a42d585850b0e160c098812117ea0d246ec8465165e0ca409d818b12a504860908142805316ac2c385850dbe1f5c3ea83310cb60dc4014847c8287219c2c187ab0aee11b45fb848f1fa2003c7e982090dce3f62090c5830286123c8558121055d050e03e88170b56161c2c2868313b617342c188670a72057c601888b091e04c40a181511052024a0a8c5ab0b0a161c25588790cb61b7c2d3855308ca188c01785430dee127403e88170d06222c2e28bf50b06024c10483df066604ec0a8854d0f161e1416386ef201e429c01f88a1216105465dd851f0936258c4b88d67007e003c85e414380fa205c2d585870262219c2c284650dbe119c2448b1916961104283856d0d9e1c0c12d831d062e2f6446a412188ca219c36f81e91012150a03ec48f00fa04842d5918b13b604d637591b482631b7c2d584cb131101f60908abf167216ac9bf858300fa127447181ef005e2c943008bf5007e04d437580fd13b642da03ecabf02862c94098850d00fa13742d5937f0b060544130407d8262143455f8b390b564dfc2c1899d277e01f468080150b8a18040178b25007e04d42939225093505469f0852712de258458b849a82872c9401f413197ea16ac03e8585096204c42558878826b460c81590ab117244a2098c6df0af2006c5978aed0b5612242588b3906ce01f42e380c926fe04d416384dd0c0200bc2c18131152e00fc04284c112ee22a41328a68826f03f47e8413585ba0b7a098c58313860bc45ea41218dbe000c0908061278e270a090c003043a2cbc2c186ef21a2048400784f10a7e04c40fc8518826348844a941218dde262438e800f2391046601f84e50076110c81740f1850e0a446cb87112331031652191a101da45cc07880c5040e0446373919a809301248b940f181e2012601f93c30dce467c8cd80390e2e059c81790f1120e12742518feb0016054c72f804904ae22b2078c46927861b9c8cf919b15721bf440d88dd233240bc4228b67136d03b63738209233502561768cfe81272c2404940678e261e0a020c91700820f5c0a188cb172e0c3c14e82a70852) (q (ReplayFast.packedGroup 6 0x1c08080ff21ea42cc308802a812b00f407c8a1080131b9c04a84e509c600248d18a952065002636b887b001203e48184033816e00cc8d1409581b24f844b68955012903368178041215d025623b899508da20c45868bfc80d700548c58095092204d200ad1a1019a01ac2338095007e462c00a80d90032468498a815880d74684066917d00d644dc8c586eb157246d2035d1a1012a00fc0b0804100d640e4000805500b6139406c916d01b625b49f0918a80d7025401f8041207213940358ff317da03cc366828b02ce45b2035d18b012a00fc035815a812b025481c918b01ee44dc08a91a1020243ec37591b5167e013c8b64115a316064c87d80fd217226e409a40f781ee45f4371815f21f6006c3ee40f781ee43ec08080fd234242e44dc816a81ef03dc85c80ff022903de04a9039002e2eac1a580f722da46a448983af27ed04560c991a081ef005c57f870f01ee025481c8ba10aa24684015800681ef025481c84dd09d646a438786dd02be43ec72491a101fe42e405cc017017102568c58095028242e40088bd1026903ce23680f70b16045446088ff12b207fc23981a1045e127401f9381217203cc2c3863109a9045607b858b08da01c40ca811504e2080c85c890301e648c494090fb0342161c318803e81ef11dc99e8959066a2304038819501ee2d6485c40f788ee2564460933d066a4a040fd923121f60cc41eb80f6822b06542c58115033d06868be84e51e5211dc6bd858b0bc2068448188c5248601c40378b2d097e0654327855f0cde09c43a990b913261644918861a834345f46bd849d09ca11dc2c581ff034208bc45e938112da42e4596838301e506860388203032a379c0cfc2712171064e8c58631021e04d20b5c16b236904960fa81248323094c105418f8dc2075a0c6c041035d024623f809083171b440fb41878dae298a0abc71702ad04ae38b812a82f300dc218417588b2092a0b9c71707a105c622383d2808f000c023416d813e023a0b4cb250ba1025604a91a0804b300401284cc82bf1ab45d2415d84aa1b5c3a387030f3e298a04ac0ff020242e402090fa80d70574251806b012a40e2035c4a302d2057c8d482ab00d6491a0afc4e302bd05a6251851f0a4e036449882ed050e0aac8d484e30f1a1e2467f4095941e147c29380d905da025421791a8812b24c414387eb0f1202520a0c285231603f487d869b026900560a090b9050a149c37386eb235e46d436a8b3723520054261868d0c0240e42c4843b0b0d005637391af0daa2cdc8d481412172149c4b6925302d200540b6416982d245b40148007207251045a0913700fe3fca0b6c6eb236a1b5429a85a508b6050485c8509067a1dcc26a41418dd646d40b4916d045244dc0a0804f20710506293804121f604048d085ad0e4a161c8d48601028105ae375918a82d3462c104815c82c305648d0415f8976349c4ac86eb12e246d426089952342280407f80412171057637391ae82b7462c08080ff21f642e4020903909ca00ac3758007159646d20acc10121f505561aa81b882a74524001918082a3116422882c11aa1052e12d89f50896052a09fc3f3151904b6893892907ae45f42419175008229cc81493ed000e0a44093c295108a4a3a089d16f0fbe4f348bd85290dae449c37e917500a6010c8ae4053a2de1f7c29486d714460f0408982fb007a014a089d3cd22f62cfc875892f096903ce8d0859122f902768bd809d22f903562f4819e816b112422c82f50295008636c9293159e1d1c1d480f2800b1b448c0800522be008404480d522fd022635380a6800b00148c086d10302462c35386fd22fd001638891810da2162c2c78591230e42ac505834f157a1f54002850b073e055c04940218b1e16448c390ab011244a4145802111fe48a41bd82668043162c2c791870b2242ac0449129004211b43258d87066a08bc28580930e161d1c0e88811186612e4005811322fe11a4a1e40a789ca462c05a812d12da255423b858b014e163c093412d806e43b434b81278aea460205ad18b09ca12ec8c180b509820484300915f051e049c4d989b5118a22a45ca8071113241940ca816d075e295c8764127897604848af828f09ca12fc26086010a3e33ec39788430f121d748c287130f061cd416391891ece027448e86d725024f1c23b857b230102d68c1918b09ca25b44bb88bd12aa26b44548d7b08ee178405a915f051e22647b392f30e5e0b1c205875f060e157c3c48795230a26f44e387130f0624ac4a2851f05aa2d0425340b589ca25b44aa8477117a460c8c5871b016a13944aa84770b1635ec24e89ad2306018c3b680070b1e460457c9129076a4cdc05440b5a316162c0318093024e0004002805b00ae27bc8769065000e04042cb918121561ef405a812d0dae054c8948b1f1fcd049e1c9918a824300fc272812100c605440939181027e1b3c38b8995012504fe8c1813f05221b5c8944151807e1394090942a827f139409084c10c0212fc0319183024e46042c389af0b16231c46d80710eba46140b58b9d21d9049e26086010d2e0a54876918b00b60d8c1ee89d70322100c4058997109104862608601000a11ac8c08697052a43b48c5803706c60f748c1828713ae0644421819511ce1cc2089c0c12056139414580db122a25b413384c1052a0ebc3008bb12315) (ReplayFast.packedGroup 6 0xc6003804500e6026c8b980530232016c012803f12e226849f080d900ae0bb44988031050e0a8c8cc84130e5e40bc4f4806b0f12147c033409b80e6011404ac0ed0049016e012804500e60442022c101004a01144528045012a2bf436b805b008a001c268810100e6014c01f90eb203a2d140c08a0080b70114371810100e60fdc25b40458236119c04a80c5008a006c0318933078e016c0b9845902a9016e0128053007e001c062811b08ce025402285f3003624cc06c852701fe016c035860f098625cc4f6809b0b321b9c1d793f72165026e5d590b080b7031408d8467012a01142f9801b12661b8c02d88b504fe0bf40b88092808b018c04d808f0f52011208dc0950256046c893412b81fe046c5d590a88237014c01f80c5000e2d14307892900d5031607f8095000e03140718835012a40845d5900e818b0094029803f0236137406281210dce04a633d80ea8243138c50880412161046e2c7802500a600fc19d84770c1e2564373806b12e203ac9f0898101b103ae8198041216502de05b8fc6812b07ec0298b8112520252071d0a9008240a204ac02500a600fc0fd80950a3e149c06c8101005e15241768e75012502560128053007e001c035809501c607ec080802f01d61c440b340eb81fe07ec029803f025a119c01286eb03f603ac08d80d91266006420c90b6823700943758053007e39d407bd1a718122952075c04119b205a2071c60f0b1e128c339843312b212644c5409580a600fc035860f000e025407180e1168a3fb4075903081c7014c0fd8b8103f600943758053007e0f5c0968bcf1cbe3fc204ac71100a607ec0808167005d022e04a902e807701cc029803f0076139491a902e804b01cc8c080252775021e060902a804b038c045916f00e6014c01f80412056021c00b800b22523f9c08d88bd24a625546bd8005004a460a043c0f7011645bc020902b00a600fc2728073010e44a408d8b27000a0ed208dc0530235021e07b808b22de014c01f8041205613940438bb9050e2c9c08dc96d024103de1a78086811701ec043c053007e021c815808b09d2460c388816701c701cc08d408b80e64604956892900a600fc0399181000e021c815808922de022c2c990ab00b601ac14a896d117a2eac1eb818d095e397c552912901b23f9c0498b1f0256460a045c053007e021c81580732302001c7868f09020243b402d808b00d603fc85580b107ae460c72f8aa502ae024a058c60f052a25cc4c2857f13da25b44cf89ad108a2e4c39887b50f762094410830d05260e3c3f1840f0eb61bc2045c0732302040449490ec8113163c0444087816201ce029803f010e03dc014808b00e640aa045c06301ee021c04586e3003608a40e490ab068a038c12e408b80a600fc03180f7010e44a40949183076a13a404590ab0d4a4a740c189bb0c0231cc260826f24a1022e029803f010e04a48c184e900c644a41da80f70052001c19c8855024a240c03588c52462022a094cab701ed0496148823c81ef021c0298491231203dc8558125010e1c5c9cd40f7810e45bc029812f000e04a4815803f0922290440181350b16161c60c86012252492424e80a701262b3c8c183b501ed04d6029803f09ca021c23b9237024104a60438053007e04bc039412582ce097207bc41312d626ca062c053007e138c0629021054a2842062c2a3055644ba054c34d0b8102364d68079050e104a043c08708d650ac04686eb00a600fc38b8b9d255e2fc436b8007005e03142488a4122f6469c5eb880309c6035405480f714a903560c1805108222dd406a8341128e0db41d640f785220cd4306806b134a362c20940c580a61bac0628491216d03160298b9d08d64abc36b895281531bac8bd91a717ae02a452a408d80a61244104809280a70504104824900a60504124808d040e001a046c141018a098c36b813302b21bac046824901ee03f449790b681ef0314094863104c61b5c0a08133011e0234124805f097a01ac07b90f3211a04d4092413385f600f409941598492023406290ab00be1c744b3863104b90506046824900be031425e806b01ee1c7423489670d9e1b5457c8bc11446014c3008c2f000e0ebc0ac86e7230605048554159a34642cc0a0c599026b22bc0e741258492017c06284bd00d603dc38e8ba109b643ca06dc0fd2161023606281290c3e18c420e812505f6083c02f871d089e04bc04684c901b6107c26b412994620312092c249018a26e404940db9482140457040c581b6092459f90f12302031411041158b421f542f8858481ef1b4413140db964a017c51183d708be036c07b8469020203fc4fc908d02c62fb4565833521da3f7400384a30b1e0e1c37e87231036275487940f781ee014a07cc3fb066103de02f83c9020203fc59f908c81e740ac275918281b715dc0478129013502de0208fd0812b2c9427b80b7012a00fa05bcb2509ee03640478a4316c6458c878828b10ae08844629281264e11cc1af8feb093a2dda04acb2509ee0364047809522c608dc1be8510812b215c92193e1230100ce097800680131b9c0068009007a025423580331d8624cc36b93c7206643d48b38873161a42ca04ac009012a00f400686d7030a03e405b871310fa036c28a83e9024a13b440787f481b7061403c83fb030e4bd452f40b7807a1b9c112919b2066)))) (q (q (ReplayFast.packedGroup 6 0x74239803b12b225c404086ef0b0e180492489a100de0354369829112fe1cc419a88430fad0356024863901aa43a45a690e081ab161c05a804926fe18c41f08be6803b00ec27580490946007442180db1ff203543988287052201e489f40db803a210c24e803b09d6012406d8731052218e4275884301b61cac3c48587016a11f437f87bf0661036e2c38601016a11ac4d99243165a1b4c06d83e110562f0206dc04908d6036a00ec03b009211ac00e89b3248603542c38601165a1b4c55680db8d9e2f7c38a8be881ab26cc921808180de012406a401d807601bc024801d2486020406ad1070b0e02ae02486010c622cb48e84081893a13ac02485870c022cb437386eb0155007637389030946127401d84eb00c6012400e91d71ff2057489f829103fe2c3c397822f066a16143c4870707660cba00ec5870092018c037849d09460354318890309d61b4c3b687d7066a2c3c57180490102007400182410002459a06acfdf220a0574103802e81571b4c3b691d30a52476201dc4eb0aee0a3c06a80db112601c425184a1093e22fc46188c524f624744d98f6711322914397929f07ce102c3268309047e1e544de89c7139227046a1892b270e263c62b92db0b361bac007880105aa1254086803b020e08e41b48397127207ac0f880aa81b70354275806f0aee036c52289b3136a4a044548473113212841f280de81b70fc414784eb01da4bcc06d80e70fd503b61f884eb1182256407640db87e213ac06d80ed88e6039e25080df8216193c15040db87e2193c2759281047e36ec4e388ed0216069206ac28f09d601bc23b88db12ae25644af928112c2230491489a124e64bcc6c180711ece226452283130ac20fc432a840b0dd608fc0078dbb012e4a8c4de89c713922704384938711da315c96d80a5034a042408283690c9608e449d88010bba179c24d406f8dd62c9406a80b5001e01bc01f84910f4a469c89a828f10e626bc85b88a926764fda037c06f01aa003c03580b500922bb444d8a0d0a1a162c8d386e7051e13ac8d68a85012205b206ac0b500921bbc06a8b250dd61b9c8b591670cc2031206ac06f00921bbc03580bb184103160248491018901be40b8049017e01bc37786eb018b2c948b5406f902e02fc007806f018902fe024892f06fa175405f40c5816a1bac59291a680df0eec2bb828f09d6226448e89151152231494089ad1b0601bc0389231147a11cc23b8a45253e1cbc2af864f0942162c42283130b0a161c2cd85c50c0226444c692d3114e350c4a780df0f2a14b40e588710d0102d659280b5018a00042488092818b2fbc05ac0d5018a02d406ac829019f2c9404940c58aea01244dc869b06e502d636e8b3700c902a63688799016a052c54c409b8dc214a204cc03f15da01aa04ac0d9007e149c3758ff101ee45ec85b8093006e140c51f92e9169d022e25192470dce13740948120803b134c00e808e810311ac5f685af062205fc1384067811e42840a38fe2808b04f48554001825e019c418809909222d34001803f01020d3419886e1022a1544000802900922e349c483750a7211ac41489ef01160f7c02283f50b4e04fc0e683f90b1608bc3e886f90c7a0cf42c4813b06b628440248095149205ec06786fb22be42ac8c1887321d902666d585d301dd025650880490d5e35fc3c2851f0a761b142a688bb05e62d0469c84a32305022e2a88b8d27121b8420b81910286047c1f583210e0612e42b286af1afe1e12040c029169a020400186eb22f5019e2488029164a019c045917b00521bac040408b80522c9403386ef010301248db800f22dd019e0248b2508d6019c03e8081001e44a43e2814d230502060248491238e1bb48af40678dde019c039c049164a124421c4067825e2c94248800f007e01cc0178073001e2c940338bd50f8a003c06d4073801e2c9400e808f00ce1f14314406788d6053200ec02908d64c54073801c80b7012489286ef2275015e893800f2271014e00787a50f8a40c2025c0492252457c040916f0f4a40aa024c05300960094024854d000604cc08b40538092153402b888d0726009400184bb00962e7401780fd009215341f483cb12620fd423587170d9e0bb42488933055e299400882c480a326cc209404b96ba0092024c0490976009404f84f7000605b437786ed08d6012c5848a2f0e2e20a4367816717e24e145af802f241e0b9c4d8896b01fa17344d982af1006104c06a82912091012604f892f0091012e04f892e8093014438e8025000605b404f86ef0dda2c2404c88292092012c0248b5f20122c6c1734051804a027c11340498e3a4e1201dc291021a042c10188ab10ed00c608e8824804b2c9401d8031004a02a42a880170489011609b8fdc804b00c401d802500920f5c5ce8a730089012601d80531701011607f8130807701cc04a807300620094029803b09160124035403b80e6088c0398025173a0442018c04500e600c404a917280630114039803111ba001c029803f007642bc5fd833900b6466c38b8067205e01441c9806b15ea4664155923507821382033c04500e600c446e800700a600fc07e84e521e203c40da405b8dce009201dc46d008a01cc018802500a601240358a9707b20e4c01d8051011500c6022807300a6016c38b809b22e6046436b92630062256423b86ad17f5) (q (ReplayFast.packedGroup 6 0x1b5400e915f0dd62bec062401d80ca0b5c592803f003a0364014800700ca1b549e3806b00021d6405a8059067201448c18f09009a2114146855702de016c8c4827500260ec41db82c90a424a8c4e987ff0f6d01465928029000e000419c86d5003a036403293c700d602d429386eb00a2016e0008845051a19fc00984c313a6180451587ba80b31b543528b2501f501360008b250092006e021915e8027000493988a913b9000600e8b2500ca023c001800100a600fa000cb25003a023c001801300361bac000892f22f50006592801d011e000c0328049016a024403584bb0002001c009804d01b201648588c0f10ea3f44046896c80b32c9400e808f0006019405a801301b212ec00080070dd6009c028c92f234d00ee00e892e80270134592801d011e000c855801b22de02d48c180d9007601940248051000e165c02c803f274626bc4ac88c7115225c436b8091172a01ac8158af500262e6a02cc01d011e2c940268003215601944fd825c80a71b5c2944051803a01c4047401b803a023c00d86e30a6a072419f8345005201941068d07125e05d4601811e809b007443f808e8097038c875403b800600ce00e892f00e5009e43a9237274500760198027164a0074001805a80670074377802700ca01240198001025e27ec1ab90ba8067009c01d8049207600cc02591b709d6007405a80030f2e052403082bf238a21142f2812515de42ec19a858b05360cbc2c283b30f59012e0248027003a000c030802900ee01a43934033803a02d40248259004f003c00ec027097600742488080804f02d4592801d0076019401f819700b218c402690f301fa0f24858401d964a019400e8033004e00fc02c848100e5009e0248b25004e00cc892803b204e0074014800709d2012c035812506722bcc8534033804e00cc0288b25097644a42488bd680a3009c592803322520074032803f00b212045eb4033964a007401480070076019405a8049010a00cc01f8099032e01643188601090219a41dd89f88067012405a8b250076021400e8029000e009c25d8033005e012c60f806a809700749c580648067007401d8b25097600a400380bd00d62114019849114a900ce67d89b524e62e1200ec03b009202d401382bf164a019402e8053051e007402b867f006612ec9f684c10a2e000430080070b0e012c0178055017a285c03581d51af9012e0248b2500ae1854021809c80672c9400e8113007d007601d805d00a60a3c0138b2500ca0124275801d009644a403e809910ae065c4fd88c50c02014491883bb215619a4019405380760174592802700ca02d402490292042014c042803f032e09ec02c85410c3e137428e856f18562a142c585850276031a02ecb25009201748af4051964a4074875801d21d9009e0328027001a0fbc000803b016a01240c3849102e9013659280b5230640c48ba806f21e5009e026801b0dc60724026806527920134371801b0a6a0144024803b016a013400d86e302a200a4592846b0b1616b42cf8d03087a369440a80a1216203f498a802681432c940358335000e01943ac80b5009221143dd8a5500e627444e68175051e231491489a1167609945f58d8304ce1cb43988b8b19fa102c1f2855906120c0c3ff92a280a30134371806508d62bec43d86a503c501360328b25009a00fc38a8af8809b00ec59280b5009a460c7f6903122ea128c92486eb0c02043c8d3404d807601341dc809a809b2c9403284bb0002001c2488b25009201348af902b051e266402880a6809b2c9400e8a54807700ec024835319b201345bf803b164a00fc0258b2500e62f5c04087c501372c94041d3cd22f5020659280b50c52460a026c065032e13e4280804d04f6137431887b10a8212ec01d8b25037e020c06482c70b9a16142c58081013201cc08989f90c1211da040c04906a501ce592804909f500ee032803b016a198405f403b99b2019401e846b0fa6078c2ea89db278e4aac64187c1007501c6032809b0001019603280ce80bb02d4024916522ba0074813403b876620343634027816a0124881800f21e500763738027001e0a3c00e84eb00de02d401d858b0b2a165c2c3858500ba3d9c44c83af08160ccc03888c1118a25644d98473148a1cbc24f8845109a0c24057879480e3102c14787ab25e601c418383e5034a2394495893d05aa0ef404f80a1014a205c422813b0d6232045908c7880bb0a3c275891d122a23144d692f300e229143978dbb109a11ea01dc6e7004e0a3c00e84eb00de11dc46d8959118248a44d092f300e23d9c44c8a451b760fc42058845015d009e013803b0c621bbc039403b80de012401d402780de0124013803b8dd6442405d86ef21d1009e2c384eb00c611ac2c5847712b225c401393e101ca1532013c6eb0092043c8e989fb17bd007603780490076009c883801d23a213cc57d8c22803b00ec275801d0b1611dc4ac8971004e012403791070156018c23593e101ca14ca013c4eb003a162c23b895912e200ec01384bb165a4f845f08601000201bc031804920f2053c8824027803a16bc01d806f08da012402e8581004e18bc10386310d6a2f72013c049045618cc37591d30002009a02ec01d007601bc031805d0002012437391ce80bb02d402482070dce44144f9805d142e075437591d903460ca44fe401d89d6) (ReplayFast.packedGroup 6 0x76009801b03f600dc005803f00760404017804114aa139400ac76710ad002e00980150016006e17380828017000400a80930e2a002c00d80030dde1bb4007838d23fa4024393805f026642240809117172e01041eb840d050e295416393a101a201b200dc469002a024c38a8bc1004a00ec003801b003a1bac5eb8101002e0d2c6f686d721f2086c02080b926c6118407c401d801607ec234801501261c545e080070076009400d86eb020243e40208b630f4229540548ac50055006e01d8001004a028c080902b21da0014079802a802b0054022801d22521bf48c180250035007600a8045003a276495640459572002c00a804900961b9c00e80250dfa1574003858f008a0b4c7f1912f09d6025a022c063004a0214022804f1fc9011625180448097004c0894049802a004c0818021002a11a40248ab9011e1f4c8104049803a0054005804b0092040437e9031008243ca025c01d002a00948138041051101260818049016e0f3a024c28d09461574003858f008b2d9c391401d8002005401291630dfa2ae48cc804311b90056000800b0dd21bbc0078123008a00548ff8153200205f44a188f3003a08c442284eb0a450056022800f0dde000c024814922761bf42ae91c1015a0404422858f21fa2bbc00a4049808a1bbc3748003167e04048898fe121c61bf409980390462444482d8299203d0116000800f0dde004c8ef91b7167e4db2005c0010016003c3778469008a137c8df40458016003c3778469083a06f200ec00108d246fc820881b23f1005659f80412075002e0008013004a002c8af803722ba1bf42ae916500ea13ac4e290268017002c1f78015161a023c00e89c514a9007637e801c804300048b981010095007602189c520610066051902a802b002c1f78015161a023a00ac001002a1bac00c804f233d006600a800b009e1bac08087dd21f100560009181038e4ab2009c00108ce01dc02280150166004c36a88d7096612948c0902b1e123c3426e845d0b1616c4003801d10f600640358a1f0202460c87680b1007e0adc256401d802a02cc04980198032004c0228077002a02cc8158025009e457a00cc013002a02cc03b804c802700540228077004a01fc00a80770206004c04782970091004e00a84a50b6a12cc22e88d70daa004c03b8025008a0afc37380b30032119c0428021234600744ae818880431b5400a80b3004201dc0128045002a02cc0098085094a16d4259845d0daa0afc375801908ce21ec00e9031009e469a00ec00700d6218c4228ccb092a125c670855519dd004e11486db0dce0054059804500ee119c08188d709fa00fc0248013003a50ec8194049800202cc00f846711ba019c5c0401d80ee005405984670ce201ac46b84fd007e137400e833504520a2c557802f0f5203642938677248900760008229002a02cc0228077004a119c08188d70966137427e845d007e001c338806b009200bc080801d205e23741458aae809302cc46b84fd007e12942c584dd09661b9c00f802508ce019c3d480d90a4e12fc4b69253133e1ee43fe8177159e08bc8198d8722cd00565928049002a006411483ef011d004e03b802508da004a026c2292251012600a80490032119c08082290e52023a01bc02509f500560228077004a119c36a8015204e40ac52a86e7206650ec0219030802b1b5403b8025002a457c3739167004301dc012846d0a52004c01f4015809e01dc00a803f00ee012400c81010fba27e200ac077002a3fc43758fe6802b000425d828b0daa07ec024807708ce0134375805101b20404204802f00424c9c45e896d052a0052010c07709ba13a494c89cb230600dc0104051897607ec0b2401590f60052026c4bb03f6012403b801908ce013433180d8809b12ec0fd8049008a01dc2368103013e0344080802f2312025429382c70f5e28a2024c00100ee011481780250206007411488dd009e00ea022cb25008201dc02283870002011459280770202466c3739180808b00041148b2500ee011436a804108ce040c43d821100d61154500850f005e001c0808001004a00748cc8c1d0002009400e880511b901161148b25008201dc0678211005e040401dc0010a21004e08184bb002600ec0228b2500390116114807700f62c940038041204e0b4c23386d522be1bac373916b22ce05e4a1d806b22ca02142748126807712ec0228032805300ec019802900261bbc0cd804126360d3c81d91c90e4e142c2c586a6807700cc01480130336010401d80458dde46da01dc0ad00761bbc81d403b8b1e1a9c06b403380662c948ae40338052004c0198b25214d00ce0208b25204e1394019915f26360d3c03586a70dd6162c285916a8067000403a915e805300040148b2522c500a60008ad680272c94000801315ae458a009c1010025007600090bf00ee458a009d0e9000600ba000c0490026000401d87268027003c000c0290066000401d8b25002600fc3e2801c805300ec04040138076020400e8b25000200a4019828d00ca1c545f88007002601ac44d858b150a13ac52a4013964a0004019828d108a004c21f8a54805300cc000828d164a019438a8bf1000e293c0358845008a00a402089f9119e0eec48a8669135a18045ad8be4803b007404d404580660004146801d0bca026a014cb25008900760328b250092))) (q (q (ReplayFast.packedGroup 5 0x43c40b18e5f171e0cd41f983af0036023c006818f03322e8c0c58007007e009c8cc4011964a1bbc00586e7000a005c07f90b30032403c00890b9000211b400281631cbe0cd41d7801b2142014c418803f17fa1a9a00dc23b0c9500460028b2501fe1bbc00580110a96423200cc6ef000a03fc00082210186423200bc6ef01fe2c9400290a908ce1b9c004939f0daa21ec85c820d2142235c26e8e731cde040484680c3201e00549218295002714a401f400980022c9437386ef000a124c592800b0dde00140048011211a01545c781631cbe07645fc83f3169203a408f401180021bbc00282208013000459286ef01fe00248b987a9043d00260008b250dde002c07f8f171e2a004401e8025002600fc5f1891d13a2005446e800900f206140ae818f00d60a1c19a849d000e099c924881d1575005648e89031b0e192c57b81451451004e000846907de1c5413d800d1782137446e88c9000d0046000803d0dde001480780ff205d002e59286eb000a1bbc85b80ff00750016592801b00220094081800b002600fc01980050032007400a804f00ad0056000801d0032004c0058011000e005c0128103007e00cc2728021002a2372010c0190016004401f84e5003a001c0128101005600ba00ecab90009006600980110206008400080130016004400380170dce00fc0128103006600141bf80192336033455c88dd003a010c8cc401d804a0df472f8163058613bc06987650ff62d244c1878b0e8d00663738007007e009408180130066040400c8ab9008203ac50c902102f201ac0b180430c1e0cd481884450e160a1c2704019957200ba00bc001007e45bc8c080890031004600080050016004c08186e90dde003c00b801100360aa400e91e316fa07f490484352419007600086ef0206004c007801700062e740178029006a00744784029800204048f5401d80021c5c377837f165a25cc4f6837d1cbe0b0c1d788ad05b61e7c3c0886d104e47fc5a2921080372b2c00240118002040c009800b0dde003c00b86e9000600140088b7d208a01045c04017a36e00a48de401180021bbc00187170072059c5c09040800b000400580130126006c00286ef0dda003c1c680f523fa1c9c03087172426183c00b8a550022483c19d80e109ba2f145af40118822004438b8abd069e29cc3698bc10b66106c1e08047023e204c1cd8700802f00048fe860f168a1a9c596920f0b1625cc1a78a730da6059c3eb89ed075e210c01840058002004c00d800b007600dc01f801d002e44a4022902b000a0a2c04480a72306001c1bd8ac2808b030401d4017802e15440038089010d007600e887f17ad) (ReplayFast.packedGroup 4 0x42bc233887b2172183ca1d90b106fa397c1d78bad201e336406c8527098625d44b9886d13da1fd42cc8809000d00260008b250012007c37780250dce1bac002800b216e429c85990a906fa397c0b182c3075e0cd40068bfb0da62024294836f27121fdc3fa803f019642842e784ef0e86006c2b880d9250e149c045400d964a1bac00286ef216e058c19a80092152128c1be801f001a20249c487f72142173c3a5400d80020024251847512b6268c4ab88b70dce1bbc0028b25216642bc37590b7000e04043dc908d0ffa008c0bc802d217208bc3f381d12161002e0008009164a1bbc00280250dce03fc01d919b22e60df40b182c3066a002c0038bfd0f9a256c07e89a321e21ee43dd81790ffa210c03587f5108a4664368943b0e161e6427081d1040a1d32005c0010dde2c9401d8163066a397c1d7837d22e61b9c8cd802522c6002400f86d3101214a49c487f706ca1fd401f88dd0b9e22245b4801b0ae204e48cc902f250e1e7c3858384801300043778025000a2c945918001164a1bbc002840500022c943778005002242bc004800101fa030c878400980021bbc3738b250022466c78b8f1500120364817800b22e61b5446b820d09ba237400a924327c2004a005c0010dde0044592902f0dce466c00290af00120364005802501fa)) (q (ReplayFast.packedGroup 3 0xe0008003237e001417740038006001401280ff02020abc73a90928007000c00091eb167e443c00080050359000e0008025000612ec0028b7d218e1c5c0b38952801300149dd4007800e03fc000800b00121b5459286e70dde14a48cd400b8002001c00486d508ce2c943778025000a00fc005800d01b203fc293803b22c6397c0b1943b075e0cd48cc85570dea237481783d504450036000800919b22c94377803f0016001c36a8467004a21ec07f803b22c640bc72f943b075e466444c8bad123a0374500400b8002001c59286ef0dce0672003c00900021bbc0028025164a429c37390b30daa1bac85b8529007e) (ReplayFast.packedGroup 0 0x3800100062c940024003801e000a002c0092301)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44376 : (runProg 6 (evenMask 217) (s44376,get4 s44376 0) p44376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h75 h89 h99 h116 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s44376 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z3073 u52 52),(R Z6849 u99 99),(R u65 Z20 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3880,(R Z7787 u99 99),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1559 96),Z5146,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,Z6029,Z2295,Z2295⟩⟩,⟨⟨Z285,Z3251,(R Z7138 u99 99),Z285⟩,⟨(R Z1091 u81 81),Z4632,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1755,Z5290,Z1755,Z1755⟩,⟨Z2427,Z6196,Z2427,Z2427⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3493,Z7427,(R u9 (R u1 Z424 1) 9)⟩,⟨Z1201,Z4828,Z1201,Z1201⟩,⟨Z1958,Z5508,Z1958,Z1958⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6404,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z654,Z3686,(R Z7598 u99 99),Z654⟩,⟨(R u75 Z1405 75),Z4958,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2110,Z5766,Z2110,Z2110⟩,⟨(R Z2835 u115 115),Z6601,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3126 u53 53) u57 57),Z6946,Z158⟩,⟨(R u51 Z943 51),Z4080,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1602 96),Z5203,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,Z6064,Z2327,Z2327⟩⟩,⟨⟨Z308,(R u112 (R u96 Z3310 96) 112),Z7202,Z308⟩,⟨Z1126,Z4734,Z1126,Z1126⟩,⟨Z1820,Z5364,Z1820,Z1820⟩,⟨(R u48 Z2464 48),Z6297,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z501,Z3527,Z7466,Z501⟩,⟨(R u96 Z1242 96),Z4875,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1981,Z5580,Z1981,Z1981⟩,⟨Z2734,Z6437,Z2734,Z2734⟩⟩,⟨⟨Z692,Z3760,Z7617,Z692⟩,⟨(R u96 Z1450 96),Z5005,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2165,Z5816,Z2165,Z2165⟩,⟨Z2876,Z6649,Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z187,(R Z3157 u121 121),(R Z7002 u99 99),Z187⟩,⟨Z1018,Z4212,Z1018,Z1018⟩,⟨(R u32 Z1638 32),Z5228,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2347,Z6112,Z2347,Z2347⟩⟩,⟨⟨Z342,Z3375,(R Z7248 u99 99),Z342⟩,⟨Z1145,Z4755,Z1145,Z1145⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5455,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2483 112),Z6322,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3595,(R Z7522 u99 99),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 Z1336 89),Z4910,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2019,Z5671,Z2019,Z2019⟩,⟨Z2773,Z6481,Z2773,Z2773⟩⟩,⟨⟨Z720,Z3828,(R Z7655 u99 99),Z720⟩,⟨(R u89 Z1497 89),Z5053,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2187,Z5865,Z2187,Z2187⟩,⟨Z2986,Z6708,Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z244,Z3203,Z7095,Z244⟩,⟨(R (R Z1063 u5 5) u17 17),Z4484,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u96 Z1656 96),Z5263,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),Z6164,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z379,Z3437,Z7399,Z379⟩,⟨Z1184,Z4773,Z1184,Z1184⟩,⟨Z1927,Z5486,Z1927,Z1927⟩,⟨(R u113 Z2557 113),Z6364,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z618,Z3644,Z7570,Z618⟩,⟨(R (R Z1381 u11 11) u25 25),Z4927,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u48 Z2050 48),Z5730,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2795,Z6568,Z2795,Z2795⟩⟩,⟨⟨(R u75 Z767 75),Z3863,(R Z7736 u99 99),(R u75 Z767 75)⟩,⟨Z1519,Z5072,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z5962,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3006,(R Z6784 u99 99),Z3006,Z3006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u116 Z3080 116),(R Z6854 u99 99),(R u65 Z62 65)⟩,⟨Z922,Z3885,(R Z7791 u99 99),Z922⟩,⟨(R u32 Z1573 32),Z5160,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2309,Z6036,Z2309,Z2309⟩⟩,⟨⟨Z289,Z3255,(R Z7143 u99 99),Z289⟩,⟨Z1096,Z4656,Z1096,Z1096⟩,⟨Z1759,Z5303,Z1759,Z1759⟩,⟨(R u112 Z2431 112),Z6204,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u9 Z465 9),Z3508,Z7432,(R u9 Z465 9)⟩,⟨(R u32 Z1210 32),Z4852,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1963,Z5537,Z1963,Z1963⟩,⟨(R u116 Z2680 116),(R Z6413 u99 99),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z664,Z3708,(R Z7603 u99 99),Z664⟩,⟨(R u32 Z1420 32),Z4962,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5792,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2840,Z6613,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3133,Z6961,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4100,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1606 96),Z5213,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2333,Z6072,Z2333,Z2333⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3328,Z7217,(R (R Z321 u3 3) u5 5)⟩,⟨Z1130,Z4738,Z1130,Z1130⟩,⟨(R Z1844 u52 52),Z5389,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2471 48),Z6301,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z505,Z3533,(R Z7492 u99 99),Z505⟩,⟨(R u89 Z1281 89),Z4887,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z1992,Z5586,Z1992,Z1992⟩,⟨Z2754,Z6447,Z2754,Z2754⟩⟩,⟨⟨Z697,Z3764,Z7626,Z697⟩,⟨(R u96 Z1457 96),Z5014,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2169,Z5834,Z2169,Z2169⟩,⟨Z2890,Z6677,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3165,(R Z7007 u99 99),(R Z191 u67 67)⟩,⟨(R u116 Z1024 116),Z4228,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1644 96),Z5234,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),Z6124,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3384,(R Z7260 u99 99),(R Z349 u67 67)⟩,⟨Z1151,Z4759,Z1151,Z1151⟩,⟨Z1901,Z5468,Z1901,Z1901⟩,⟨(R u113 Z2507 113),Z6334,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z581,Z3615,(R Z7532 u99 99),Z581⟩,⟨(R u89 Z1340 89),Z4914,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2026 u99 99),Z5700,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2777,Z6489,Z2777,Z2777⟩⟩,⟨⟨Z738,Z3832,(R Z7659 u99 99),Z738⟩,⟨Z1502,Z5059,Z1502,Z1502⟩,⟨Z2203,Z5871,Z2203,Z2203⟩,⟨Z2990,(R Z6722 u99 99),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z263,Z3208,Z7100,Z263⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4520,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5267,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2390 112),Z6177,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z385,Z3454,Z7411,Z385⟩,⟨Z1188,Z4777,Z1188,Z1188⟩,⟨Z1934,Z5492,Z1934,Z1934⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6372,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R u9 Z624 9),Z3658,Z7575,(R u9 Z624 9)⟩,⟨(R (R Z1386 u11 11) u25 25),Z4931,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨(R u112 Z2065 112),Z5741,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z2805 51),(R Z6575 u99 99),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z777,Z3868,(R Z7740 u99 99),Z777⟩,⟨(R u32 Z1531 32),Z5097,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z5978,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3018,Z6810,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u116 Z3092 116),(R Z6908 u99 99),(R u65 Z66 65)⟩,⟨Z929,Z4016,(R Z7795 u99 99),Z929⟩,⟨(R u32 Z1577 32),Z5178,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2313,Z6046,Z2313,Z2313⟩⟩,⟨⟨Z293,Z3264,Z7192,Z293⟩,⟨Z1114,Z4696,Z1114,Z1114⟩,⟨Z1763,Z5308,Z1763,Z1763⟩,⟨(R u112 Z2435 112),Z6220,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z472,Z3514,(R Z7456 u99 99),Z472⟩,⟨(R u32 Z1219 32),Z4861,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1970,Z5558,Z1970,Z1970⟩,⟨(R u113 Z2714 113),Z6417,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z669 u73 73),Z3715,Z7608,(R Z669 u73 73)⟩,⟨(R u32 Z1430 32),Z4970,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2145,Z5807,Z2145,Z2145⟩,⟨(R Z2862 u52 52),Z6625,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩⟩,⟨⟨⟨Z179,Z3145,Z6966,Z179⟩,⟨Z992,Z4152,Z992,Z992⟩,⟨(R u32 Z1628 32),Z5217,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2339,Z6085,Z2339,Z2339⟩⟩,⟨⟨Z328,Z3337,Z7222,Z328⟩,⟨Z1137,Z4743,Z1137,Z1137⟩,⟨Z1859,Z5423,Z1859,Z1859⟩,⟨(R u112 Z2475 112),Z6310,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z509 u73 73),Z3564,Z7497,(R Z509 u73 73)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4900,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z1997,Z5634,Z1997,Z1997⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6457 u99 99),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z705,Z3814,Z7630,Z705⟩,⟨Z1475,Z5020,Z1475,Z1475⟩,⟨Z2177,Z5848,Z2177,Z2177⟩,⟨Z2962,Z6685,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3181,Z7040,(R u65 Z226 65)⟩,⟨Z1029,Z4284,Z1029,Z1029⟩,⟨(R u96 Z1648 96),Z5243,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2362 48),(R Z6136 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z354,Z3394,(R Z7264 u99 99),Z354⟩,⟨Z1167,Z4763,Z1167,Z1167⟩,⟨Z1912,Z5476,Z1912,Z1912⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6342,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z591,Z3619,(R Z7537 u99 99),Z591⟩,⟨Z1347,Z4918,Z1347,Z1347⟩,⟨(R u48 Z2032 48),Z5707,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2783,Z6537,Z2783,Z2783⟩⟩,⟨⟨(R Z746 u11 11),Z3848,Z7664,(R Z746 u11 11)⟩,⟨Z1506,Z5064,Z1506,Z1506⟩,⟨Z2227,Z5887,Z2227,Z2227⟩,⟨(R Z2994 u121 121),Z6751,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3225,Z7105,(R (R Z272 u2 2) u5 5)⟩,⟨Z1076,Z4560,Z1076,Z1076⟩,⟨(R (R Z1733 u33 33) u50 50),Z5274,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6182,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z395,Z3460,Z7416,Z395⟩,⟨Z1193,Z4782,Z1193,Z1193⟩,⟨Z1948,Z5498,Z1948,Z1948⟩,⟨(R (R u51 Z2600 51) u52 52),Z6385,(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩⟩,⟨⟨(R u9 Z631 9),Z3665,Z7589,(R u9 Z631 9)⟩,⟨(R u75 Z1394 75),Z4935,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2073 112),Z5745,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2821,(R Z6585 u99 99),Z2821,Z2821⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3872,(R Z7773 u99 99),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1535 32),Z5105,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),(R Z5995 u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3044,Z6816,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3108,Z6916,(R u65 Z70 65)⟩,⟨(R Z933 u81 81),Z4052,Z7828,(R Z933 u81 81)⟩,⟨(R u32 Z1582 32),Z5186,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2317,Z6054,Z2317,Z2317⟩⟩,⟨⟨Z297,(R u48 (R u32 Z3284 32) 48),Z7197,Z297⟩,⟨Z1121,Z4716,Z1121,Z1121⟩,⟨(R u51 Z1782 51),Z5342,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2457 48),Z6232,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z497,Z3521,(R Z7460 u99 99),Z497⟩,⟨(R u96 Z1235 96),Z4867,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1974,Z5564,Z1974,Z1974⟩,⟨(R u113 Z2724 113),Z6424,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z677,Z3756,Z7613,Z677⟩,⟨(R u96 Z1440 96),Z5001,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2158,Z5812,Z2158,Z2158⟩,⟨(R u116 Z2867 116),Z6640,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩⟩,⟨⟨⟨Z183,(R Z3153 u121 121),Z6970,Z183⟩,⟨(R Z1012 u52 52),Z4172,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u32 Z1633 32),Z5224,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2343,Z6100,Z2343,Z2343⟩⟩,⟨⟨Z335,Z3357,Z7226,Z335⟩,⟨Z1141,Z4747,Z1141,Z1141⟩,⟨(R Z1866 u99 99),Z5440,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2479 112),(R Z6315 u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u75 Z548 75),Z3585,Z7502,(R u75 Z548 75)⟩,⟨Z1327,Z4905,Z1327,Z1327⟩,⟨Z2007,Z5649,Z2007,Z2007⟩,⟨Z2768,Z6468,Z2768,Z2768⟩⟩,⟨⟨Z716,Z3824,Z7644,Z716⟩,⟨Z1482,Z5028,Z1482,Z1482⟩,⟨Z2183,Z5856,Z2183,Z2183⟩,⟨(R (R Z2970 u50 50) u57 57),Z6697,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3190,Z7069,(R u65 Z233 65)⟩,⟨(R u116 Z1035 116),Z4392,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u96 Z1652 96),Z5258,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),Z6152,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z360,Z3432,Z7276,Z360⟩,⟨Z1177,Z4768,Z1177,Z1177⟩,⟨Z1922,Z5480,Z1922,Z1922⟩,⟨(R u113 Z2553 113),Z6352,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u75 Z600 75),Z3635,Z7558,(R u75 Z600 75)⟩,⟨Z1351,Z4922,Z1351,Z1351⟩,⟨(R u48 Z2044 48),Z5723,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2787,Z6556,Z2787,Z2787⟩⟩,⟨⟨(R u75 Z761 75),Z3859,Z7683,(R u75 Z761 75)⟩,⟨(R u89 Z1510 89),Z5068,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R Z2236 u99 99),Z5942,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2998,Z6760,Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z281,Z3235,Z7114,Z281⟩,⟨Z1083,Z4604,Z1083,Z1083⟩,⟨Z1749,Z5283,Z1749,Z1749⟩,⟨(R u48 Z2408 48),Z6186,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z404,Z3467,Z7421,Z404⟩,⟨Z1197,Z4808,Z1197,Z1197⟩,⟨Z1954,Z5504,Z1954,Z1954⟩,⟨(R u116 Z2672 116),Z6398,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z647,Z3672,Z7594,Z647⟩,⟨(R u89 (R u75 Z1400 75) 89),Z4952,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2084,Z5752,Z2084,Z2084⟩,⟨Z2828,(R Z6594 u99 99),Z2828,Z2828⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3876,(R Z7778 u99 99),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1549 96),Z5140,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6016,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3050 u115 115),Z6826,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3075,(R Z6851 u99 99),(R u65 Z23 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3881,(R Z7788 u99 99),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1560 96),Z5147,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2300,Z6030,Z2300,Z2300⟩⟩,⟨⟨Z286,Z3252,(R Z7140 u99 99),Z286⟩,⟨(R Z1093 u81 81),Z4640,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1756,Z5291,Z1756,Z1756⟩,⟨(R u112 Z2428 112),(R Z6197 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z459,Z3495,Z7429,Z459⟩,⟨(R u32 Z1203 32),Z4848,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1959,Z5511,Z1959,Z1959⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6409,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z658,Z3697,(R Z7600 u99 99),Z658⟩,⟨(R u75 Z1406 75),Z4959,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2130 u121 121),Z5773,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2836 u115 115),Z6604,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3127 u53 53) u57 57),(R Z6950 u99 99),Z159⟩,⟨(R u51 Z954 51),Z4088,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1603 96),Z5208,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2328,(R Z6065 u99 99),Z2328,Z2328⟩⟩,⟨⟨Z309,Z3318,(R Z7206 u99 99),Z309⟩,⟨Z1127,Z4735,Z1127,Z1127⟩,⟨Z1822,Z5368,Z1822,Z1822⟩,⟨(R u48 Z2465 48),Z6298,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z502,Z3528,Z7472,Z502⟩,⟨(R u96 Z1244 96),Z4878,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1988,Z5582,Z1988,Z1988⟩,⟨Z2748,Z6440,Z2748,Z2748⟩⟩,⟨⟨Z693,Z3761,Z7623,Z693⟩,⟨(R u96 Z1451 96),Z5006,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2166,Z5830,Z2166,Z2166⟩,⟨(R u116 Z2878 116),Z6652,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3158,(R Z7004 u99 99),(R Z188 u67 67)⟩,⟨(R u116 Z1019 116),Z4216,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u32 Z1639 32),Z5230,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2348,Z6114,Z2348,Z2348⟩⟩,⟨⟨Z346,Z3376,Z7255,Z346⟩,⟨Z1146,Z4756,Z1146,Z1146⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5456,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2484 112),Z6324,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3596,Z7526,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u89 Z1337 89),Z4911,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2023,Z5679,Z2023,Z2023⟩,⟨Z2774,Z6484,Z2774,Z2774⟩⟩,⟨⟨Z721,Z3829,(R Z7656 u99 99),Z721⟩,⟨(R u89 Z1498 89),Z5056,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2188,Z5867,Z2188,Z2188⟩,⟨Z2987,Z6710,Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z247,Z3205,Z7097,Z247⟩,⟨(R (R Z1064 u17 17) u53 53),Z4488,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u96 Z1657 96),Z5264,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),Z6165,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z380,Z3439,(R Z7402 u99 99),Z380⟩,⟨Z1185,Z4774,Z1185,Z1185⟩,⟨Z1930,Z5487,Z1930,Z1930⟩,⟨(R u113 Z2558 113),(R Z6365 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u9 Z619 9),Z3645,Z7571,(R u9 Z619 9)⟩,⟨(R Z1382 u25 25),Z4928,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2058 112),Z5731,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2796,(R Z6569 u99 99),Z2796,Z2796⟩⟩,⟨⟨(R u75 Z768 75),Z3864,(R Z7737 u99 99),(R u75 Z768 75)⟩,⟨(R u32 Z1520 32),Z5078,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z5964,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u51 Z3007 51),Z6793,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3081,Z6888,(R u65 Z63 65)⟩,⟨Z923,Z3886,(R Z7792 u99 99),Z923⟩,⟨(R u32 Z1574 32),Z5163,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2310,Z6042,Z2310,Z2310⟩⟩,⟨⟨Z290,Z3260,(R Z7144 u99 99),Z290⟩,⟨Z1101,Z4664,Z1101,Z1101⟩,⟨Z1760,Z5304,Z1760,Z1760⟩,⟨(R u112 Z2432 112),Z6205,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u9 Z466 9),Z3509,(R Z7444 u99 99),(R u9 Z466 9)⟩,⟨(R u32 Z1215 32),Z4854,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1966,Z5540,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z6414 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z665 u73 73),Z3710,(R Z7604 u99 99),(R Z665 u73 73)⟩,⟨(R u32 Z1424 32),Z4964,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2136,Z5794,Z2136,Z2136⟩,⟨Z2843,Z6616,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3139,(R Z6962 u99 99),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4104,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1607 96),Z5214,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2334,Z6073,Z2334,Z2334⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3331,(R Z7218 u99 99),(R (R Z322 u3 3) u5 5)⟩,⟨Z1131,Z4740,Z1131,Z1131⟩,⟨(R u116 Z1856 116),Z5414,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2472 112),Z6302,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z506 u73 73),Z3536,Z7493,(R Z506 u73 73)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4894,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z1993,Z5597,Z1993,Z1993⟩,⟨(R (R Z2755 u50 50) u53 53),Z6448,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z702,Z3787,Z7627,Z702⟩,⟨(R u96 Z1458 96),Z5016,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2170,Z5836,Z2170,Z2170⟩,⟨Z2946,Z6678,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3166,(R Z7008 u99 99),(R Z192 u67 67)⟩,⟨(R u116 Z1025 116),Z4236,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u96 Z1645 96),Z5237,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z6129,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3388,(R Z7261 u99 99),(R Z351 u67 67)⟩,⟨Z1160,Z4760,Z1160,Z1160⟩,⟨Z1905,Z5471,Z1905,Z1905⟩,⟨(R u113 Z2509 113),Z6336,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z585,Z3616,(R Z7534 u99 99),Z585⟩,⟨(R u89 Z1341 89),Z4915,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2027,Z5701,Z2027,Z2027⟩,⟨Z2780,Z6492,Z2780,Z2780⟩⟩,⟨⟨Z739,Z3842,Z7660,Z739⟩,⟨(R u89 Z1503 89),Z5060,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2218,Z5872,Z2218,Z2218⟩,⟨Z2991,Z6731,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z267,Z3210,Z7102,Z267⟩,⟨Z1070,Z4528,Z1070,Z1070⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5270,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z6178,Z2401,Z2401⟩⟩,⟨⟨Z386,Z3455,Z7413,Z386⟩,⟨Z1189,Z4778,Z1189,Z1189⟩,⟨Z1943,Z5494,Z1943,Z1943⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6373,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R u9 Z625 9),Z3660,Z7576,(R u9 Z625 9)⟩,⟨(R u89 Z1388 89),Z4932,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2067 112),Z5742,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2807,(R Z6576 u99 99),Z2807,Z2807⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3869,(R Z7769 u99 99),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1532 32),Z5100,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z5981,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3031,Z6811,Z3031,Z3031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u116 Z3093 116),Z6910,(R u65 Z67 65)⟩,⟨(R Z930 u81 81),Z4020,(R Z7796 u99 99),(R Z930 u81 81)⟩,⟨(R u32 Z1578 32),Z5183,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2314,Z6048,Z2314,Z2314⟩⟩,⟨⟨Z294,(R u48 (R u32 Z3274 32) 48),(R Z7193 u99 99),Z294⟩,⟨Z1115,Z4700,Z1115,Z1115⟩,⟨Z1770,Z5309,Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z6221,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z475,Z3515,(R Z7457 u99 99),Z475⟩,⟨(R u32 Z1221 32),Z4863,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1971,Z5559,Z1971,Z1971⟩,⟨(R u113 Z2718 113),Z6420,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z670 u73 73),Z3733,Z7609,(R Z670 u73 73)⟩,⟨(R u32 Z1431 32),Z4972,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2146,Z5809,Z2146,Z2146⟩,⟨Z2864,Z6628,Z2864,Z2864⟩⟩⟩,⟨⟨⟨Z180,Z3147,Z6967,Z180⟩,⟨Z1001,Z4160,Z1001,Z1001⟩,⟨(R u32 Z1629 32),Z5218,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2340,Z6088,Z2340,Z2340⟩⟩,⟨⟨Z329,Z3339,Z7223,Z329⟩,⟨Z1138,Z4744,Z1138,Z1138⟩,⟨(R u116 Z1860 116),Z5427,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2476 112),Z6312,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z510 u73 73),Z3566,Z7498,(R Z510 u73 73)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4902,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2001,Z5636,Z2001,Z2001⟩,⟨Z2762,(R Z6460 u99 99),Z2762,Z2762⟩⟩,⟨⟨Z706,Z3816,Z7631,Z706⟩,⟨Z1476,Z5024,Z1476,Z1476⟩,⟨Z2178,Z5849,Z2178,Z2178⟩,⟨Z2965,Z6688,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3182,(R Z7044 u99 99),(R u65 Z227 65)⟩,⟨(R u116 Z1030 116),Z4288,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1649 96),Z5253,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),Z6137,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z356,Z3395,Z7270,Z356⟩,⟨Z1172,Z4764,Z1172,Z1172⟩,⟨Z1918,Z5477,Z1918,Z1918⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6344,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u75 Z593 75),Z3620,(R Z7538 u99 99),(R u75 Z593 75)⟩,⟨Z1348,Z4919,Z1348,Z1348⟩,⟨(R u48 Z2035 48),Z5712,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2784,Z6541,Z2784,Z2784⟩⟩,⟨⟨(R Z747 u11 11),Z3849,Z7665,(R Z747 u11 11)⟩,⟨Z1507,Z5065,Z1507,Z1507⟩,⟨(R u75 Z2228 75),Z5895,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z2995 u121 121),Z6752,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩⟩,⟨⟨⟨Z275,Z3226,Z7106,Z275⟩,⟨Z1077,Z4584,Z1077,Z1077⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5275,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6183,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z398,Z3462,Z7418,Z398⟩,⟨Z1194,Z4783,Z1194,Z1194⟩,⟨Z1950,Z5499,Z1950,Z1950⟩,⟨(R u116 Z2669 116),Z6388,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z634,Z3666,Z7590,Z634⟩,⟨(R u89 Z1397 89),Z4936,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2074 112),Z5746,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2822,(R Z6586 u99 99),Z2822,Z2822⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3873,(R Z7774 u99 99),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1546 96),Z5110,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6000,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3046 u115 115) u121 121),Z6817,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3109,Z6932,(R u65 Z71 65)⟩,⟨(R Z934 u81 81),Z4056,Z7844,(R Z934 u81 81)⟩,⟨(R u96 Z1599 96),Z5189,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2318,Z6056,Z2318,Z2318⟩⟩,⟨⟨Z298,(R u112 (R u96 Z3300 96) 112),Z7198,Z298⟩,⟨Z1122,Z4720,Z1122,Z1122⟩,⟨(R (R Z1787 u3 3) u33 33),Z5356,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2460 48),Z6293,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z498,Z3522,Z7461,Z498⟩,⟨(R u96 Z1236 96),Z4871,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1975,Z5565,Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6429,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z678,Z3757,Z7614,Z678⟩,⟨(R u96 Z1444 96),Z5002,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2159,Z5813,Z2159,Z2159⟩,⟨Z2870,Z6641,Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z184,(R Z3154 u121 121),(R Z6973 u99 99),Z184⟩,⟨(R Z1014 u52 52),Z4184,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u32 Z1634 32),Z5225,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2344,Z6102,Z2344,Z2344⟩⟩,⟨⟨Z336,Z3359,(R Z7229 u99 99),Z336⟩,⟨Z1142,Z4749,Z1142,Z1142⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨(R u112 Z2480 112),(R Z6316 u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u75 Z557 75),Z3586,(R Z7503 u99 99),(R u75 Z557 75)⟩,⟨(R Z1330 u25 25),Z4906,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2013,Z5652,Z2013,Z2013⟩,⟨Z2769,Z6474,Z2769,Z2769⟩⟩,⟨⟨Z717,Z3825,Z7648,Z717⟩,⟨Z1486,Z5036,Z1486,Z1486⟩,⟨Z2184,Z5859,Z2184,Z2184⟩,⟨(R (R Z2971 u50 50) u57 57),Z6700,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3191,(R Z7073 u99 99),(R u65 Z237 65)⟩,⟨Z1036,Z4396,Z1036,Z1036⟩,⟨(R u96 Z1653 96),Z5259,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),Z6153,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z365,Z3433,Z7277,Z365⟩,⟨Z1178,Z4769,Z1178,Z1178⟩,⟨Z1923,Z5481,Z1923,Z1923⟩,⟨(R u113 Z2554 113),Z6353,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z605,Z3637,Z7562,Z605⟩,⟨Z1353,Z4923,Z1353,Z1353⟩,⟨(R u48 Z2045 48),Z5724,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z2792 51),Z6557,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u75 Z762 75),Z3860,Z7687,(R u75 Z762 75)⟩,⟨(R u89 Z1511 89),Z5069,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2242,Z5951,Z2242,Z2242⟩,⟨Z2999,Z6763,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z282,Z3236,(R Z7128 u99 99),Z282⟩,⟨Z1084,Z4620,Z1084,Z1084⟩,⟨Z1750,Z5284,Z1750,Z1750⟩,⟨(R u48 Z2409 48),Z6188,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z405,Z3488,Z7422,Z405⟩,⟨Z1198,Z4811,Z1198,Z1198⟩,⟨Z1955,Z5505,Z1955,Z1955⟩,⟨(R u116 Z2673 116),Z6400,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z648,Z3675,Z7595,Z648⟩,⟨(R u89 Z1401 89),Z4955,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u9 Z2090 9),Z5757,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2829,(R Z6596 u99 99),Z2829,Z2829⟩⟩,⟨⟨Z883,Z3877,(R Z7779 u99 99),Z883⟩,⟨(R u96 Z1556 96),Z5143,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6020,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3051 u115 115) u121 121),Z6827,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z3077 u52 52),(R Z6852 u99 99),(R u65 Z30 65)⟩,⟨Z920,Z3883,(R Z7789 u99 99),Z920⟩,⟨(R u96 Z1561 96),Z5152,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2305,Z6032,Z2305,Z2305⟩⟩,⟨⟨Z287,Z3253,(R Z7141 u99 99),Z287⟩,⟨(R Z1094 u81 81),Z4644,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1757,Z5293,Z1757,Z1757⟩,⟨(R u112 Z2429 112),(R Z6200 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u9 Z460 9),Z3496,Z7430,(R u9 Z460 9)⟩,⟨(R u32 Z1206 32),Z4850,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1960,Z5531,Z1960,Z1960⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6410,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z659,Z3703,(R Z7601 u99 99),Z659⟩,⟨(R u32 Z1418 32),Z4960,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5785,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2838 u115 115),Z6609,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3130 u53 53) u57 57),Z6952,Z160⟩,⟨(R (R Z957 u3 3) u17 17),Z4092,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1604 96),Z5211,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2331,(R Z6066 u99 99),Z2331,Z2331⟩⟩,⟨⟨Z310,Z3322,Z7208,Z310⟩,⟨Z1128,Z4736,Z1128,Z1128⟩,⟨Z1831,Z5386,Z1831,Z1831⟩,⟨(R u48 Z2467 48),Z6299,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z503,Z3530,Z7489,Z503⟩,⟨(R u96 Z1245 96),Z4881,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1989,Z5583,Z1989,Z1989⟩,⟨Z2749,Z6442,Z2749,Z2749⟩⟩,⟨⟨Z694,Z3762,Z7624,Z694⟩,⟨(R u96 Z1452 96),Z5007,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2167,Z5831,Z2167,Z2167⟩,⟨(R u116 Z2879 116),Z6673,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3163,(R Z7005 u99 99),(R Z189 u67 67)⟩,⟨Z1021,Z4220,Z1021,Z1021⟩,⟨(R u32 Z1642 32),Z5231,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z6116,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3378,(R Z7257 u99 99),(R Z347 u67 67)⟩,⟨Z1147,Z4757,Z1147,Z1147⟩,⟨Z1899,Z5459,Z1899,Z1899⟩,⟨(R u112 Z2485 112),Z6330,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3613,Z7528,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u89 Z1338 89),Z4912,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2024 u99 99),Z5686,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2775,Z6485,Z2775,Z2775⟩⟩,⟨⟨Z723,Z3830,(R Z7657 u99 99),Z723⟩,⟨(R u89 Z1499 89),Z5057,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨Z2988,Z6712,Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z261,Z3206,(R Z7098 u99 99),Z261⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4500,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1658 96),Z5265,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),Z6168,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z382,Z3451,Z7403,Z382⟩,⟨Z1186,Z4775,Z1186,Z1186⟩,⟨Z1931,Z5488,Z1931,Z1931⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6368 u99 99),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z621,Z3654,Z7573,Z621⟩,⟨(R (R Z1383 u11 11) u25 25),Z4929,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2061 112),Z5733,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2797,(R Z6572 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u75 Z769 75),Z3865,(R Z7738 u99 99),(R u75 Z769 75)⟩,⟨(R u32 Z1522 32),Z5083,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z5970,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3009,Z6806,Z3009,Z3009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u116 Z3086 116),Z6902,(R u65 Z64 65)⟩,⟨Z926,Z3976,(R Z7793 u99 99),Z926⟩,⟨(R u32 Z1575 32),Z5164,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2311,Z6044,Z2311,Z2311⟩⟩,⟨⟨Z291,Z3261,Z7189,Z291⟩,⟨Z1102,Z4668,Z1102,Z1102⟩,⟨Z1761,Z5305,Z1761,Z1761⟩,⟨(R u112 Z2433 112),Z6206,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u9 Z469 9),Z3510,(R Z7453 u99 99),(R u9 Z469 9)⟩,⟨(R u32 Z1216 32),Z4857,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1968,Z5541,Z1968,Z1968⟩,⟨(R u113 Z2712 113),(R Z6415 u99 99),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z666 u73 73),Z3712,Z7605,(R Z666 u73 73)⟩,⟨(R u32 Z1425 32),Z4968,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2138,Z5795,Z2138,Z2138⟩,⟨Z2844,Z6617,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3140,Z6963,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4116,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1608 96),Z5215,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2336,Z6081,Z2336,Z2336⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3333,Z7219,(R (R Z323 u3 3) u5 5)⟩,⟨Z1133,Z4741,Z1133,Z1133⟩,⟨Z1857,Z5417,Z1857,Z1857⟩,⟨(R u112 Z2473 112),Z6304,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z507 u73 73),Z3540,Z7494,(R Z507 u73 73)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4896,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z1994,Z5603,Z1994,Z1994⟩,⟨(R (R Z2756 u50 50) u53 53),Z6453,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z703,Z3810,Z7628,Z703⟩,⟨Z1463,Z5017,Z1463,Z1463⟩,⟨Z2171,Z5837,Z2171,Z2171⟩,⟨Z2958,Z6680,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3176,Z7020,(R u65 Z221 65)⟩,⟨Z1027,Z4240,Z1027,Z1027⟩,⟨(R u96 Z1646 96),Z5240,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),(R Z6133 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3392,(R Z7262 u99 99),(R Z352 u67 67)⟩,⟨Z1161,Z4761,Z1161,Z1161⟩,⟨Z1906,Z5473,Z1906,Z1906⟩,⟨(R u113 Z2516 113),Z6338,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z588 u11 11),Z3617,(R Z7535 u99 99),(R Z588 u11 11)⟩,⟨(R u89 Z1342 89),Z4916,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2028 u99 99),Z5704,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2781,(R Z6534 u99 99),Z2781,Z2781⟩⟩,⟨⟨Z740,Z3845,Z7662,Z740⟩,⟨(R u89 Z1504 89),Z5062,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u75 Z2219 75),Z5874,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2992,Z6735,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3211,Z7103,(R (R Z268 u2 2) u5 5)⟩,⟨Z1071,Z4536,Z1071,Z1071⟩,⟨Z1712,Z5272,Z1712,Z1712⟩,⟨(R u48 Z2402 48),Z6180,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z391,Z3456,(R Z7414 u99 99),Z391⟩,⟨Z1190,Z4779,Z1190,Z1190⟩,⟨Z1945,Z5495,Z1945,Z1945⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6381,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z628,Z3661,Z7577,Z628⟩,⟨(R u89 (R u75 Z1389 75) 89),Z4933,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2070 112),Z5743,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2811 u53 53),(R Z6581 u99 99),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3870,(R Z7771 u99 99),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1533 32),Z5101,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z5984,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3032,Z6813,Z3032,Z3032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3101,Z6912,(R u65 Z68 65)⟩,⟨(R Z931 u81 81),Z4032,Z7801,(R Z931 u81 81)⟩,⟨(R u32 Z1580 32),Z5184,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,Z6050,Z2315,Z2315⟩⟩,⟨⟨Z295,(R u48 (R u32 Z3280 32) 48),Z7194,Z295⟩,⟨Z1117,Z4704,Z1117,Z1117⟩,⟨(R u51 Z1771 51),Z5310,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2437 112),Z6224,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z478,Z3517,(R Z7458 u99 99),Z478⟩,⟨(R u96 Z1229 96),Z4865,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1972,Z5561,Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6421,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z671,Z3735,Z7610,Z671⟩,⟨(R u32 Z1432 32),Z4980,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2153,Z5810,Z2153,Z2153⟩,⟨(R Z2865 u52 52),Z6633,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩⟩,⟨⟨⟨Z181,Z3151,Z6968,Z181⟩,⟨Z1003,Z4164,Z1003,Z1003⟩,⟨(R u32 Z1630 32),Z5220,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2341,Z6089,Z2341,Z2341⟩⟩,⟨⟨Z330,Z3341,Z7224,Z330⟩,⟨Z1139,Z4745,Z1139,Z1139⟩,⟨(R u116 Z1863 116),Z5430,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2477 112),(R Z6313 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u75 Z544 75),Z3572,Z7499,(R u75 Z544 75)⟩,⟨Z1307,Z4903,Z1307,Z1307⟩,⟨Z2002,Z5637,Z2002,Z2002⟩,⟨Z2763,Z6464,Z2763,Z2763⟩⟩,⟨⟨Z707,Z3817,Z7632,Z707⟩,⟨Z1480,Z5025,Z1480,Z1480⟩,⟨Z2180,Z5852,Z2180,Z2180⟩,⟨(R (R Z2967 u50 50) u57 57),Z6692,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3184,Z7046,(R u65 Z231 65)⟩,⟨(R u116 Z1031 116),Z4300,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u96 Z1650 96),Z5256,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),Z6140,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z357,Z3397,Z7273,Z357⟩,⟨Z1173,Z4766,Z1173,Z1173⟩,⟨Z1919,Z5478,Z1919,Z1919⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6346,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R u75 Z595 75),Z3632,Z7539,(R u75 Z595 75)⟩,⟨Z1349,Z4920,Z1349,Z1349⟩,⟨(R u48 Z2038 48),Z5720,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2785,Z6549,Z2785,Z2785⟩⟩,⟨⟨Z748,Z3854,Z7666,Z748⟩,⟨Z1508,Z5066,Z1508,Z1508⟩,⟨(R u75 Z2231 75),Z5934,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z2996 u121 121),(R Z6755 u99 99),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩⟩,⟨⟨⟨Z276,Z3228,Z7108,Z276⟩,⟨Z1078,Z4592,Z1078,Z1078⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5280,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6184,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z401,Z3463,Z7419,Z401⟩,⟨Z1195,Z4802,Z1195,Z1195⟩,⟨Z1951,Z5501,Z1951,Z1951⟩,⟨(R u116 Z2670 116),Z6392,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u9 Z637 9),Z3668,Z7592,(R u9 Z637 9)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z4941,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2076 112),Z5748,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2823,(R Z6588 u99 99),Z2823,Z2823⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3874,(R Z7775 u99 99),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1547 96),Z5137,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6012,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z6820 u99 99),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3115,Z6933,Z87⟩,⟨Z936,Z4064,Z936,Z936⟩,⟨(R u96 Z1600 96),Z5192,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2319,Z6061,Z2319,Z2319⟩⟩,⟨⟨Z299,(R u112 (R u96 Z3306 96) 112),Z7200,Z299⟩,⟨Z1124,Z4732,Z1124,Z1124⟩,⟨Z1818,Z5362,Z1818,Z1818⟩,⟨(R u48 Z2461 48),Z6294,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z499,Z3524,Z7463,Z499⟩,⟨(R u96 Z1238 96),Z4872,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1976,Z5577,Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z6432,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z679,Z3758,Z7615,Z679⟩,⟨(R u96 Z1445 96),Z5003,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2162,Z5814,Z2162,Z2162⟩,⟨(R u116 Z2872 116),Z6644,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩⟩,⟨⟨⟨Z185,Z3155,(R Z6992 u99 99),Z185⟩,⟨(R Z1015 u52 52),Z4196,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u32 Z1636 32),Z5226,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2345,Z6104,Z2345,Z2345⟩⟩,⟨⟨Z340,Z3372,Z7230,Z340⟩,⟨Z1143,Z4751,Z1143,Z1143⟩,⟨Z1873,Z5453,Z1873,Z1873⟩,⟨(R u112 Z2481 112),Z6318,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3589,Z7504,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1333,Z4907,Z1333,Z1333⟩,⟨Z2017,Z5658,Z2017,Z2017⟩,⟨Z2770,Z6476,Z2770,Z2770⟩⟩,⟨⟨Z718,Z3826,(R Z7652 u99 99),Z718⟩,⟨(R Z1489 u25 25),Z5049,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2185,Z5862,Z2185,Z2185⟩,⟨Z2984,Z6704,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3192,Z7082,(R u65 Z238 65)⟩,⟨Z1042,Z4404,Z1042,Z1042⟩,⟨(R u96 Z1654 96),Z5260,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),Z6156,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z377,Z3434,Z7288,Z377⟩,⟨Z1180,Z4770,Z1180,Z1180⟩,⟨Z1924,Z5483,Z1924,Z1924⟩,⟨(R u113 Z2555 113),Z6356,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z611,Z3639,Z7568,Z611⟩,⟨Z1359,Z4924,Z1359,Z1359⟩,⟨(R u48 Z2047 48),Z5725,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z2793 51),Z6560,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R u75 Z763 75),Z3861,(R Z7733 u99 99),(R u75 Z763 75)⟩,⟨Z1512,Z5070,Z1512,Z1512⟩,⟨(R u48 Z2248 48),Z5954,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u51 Z3004 51),Z6780,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩⟩,⟨⟨⟨Z283,Z3248,Z7133,Z283⟩,⟨(R Z1089 u81 81),Z4624,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1751,Z5287,Z1751,Z1751⟩,⟨(R u48 Z2410 48),Z6193,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3489,(R Z7425 u99 99),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1199,Z4812,Z1199,Z1199⟩,⟨Z1956,Z5506,Z1956,Z1956⟩,⟨(R u116 Z2674 116),Z6401,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z652,Z3677,Z7596,Z652⟩,⟨(R u89 (R u75 Z1402 75) 89),Z4956,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u9 Z2096 9),Z5759,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2833,(R Z6597 u99 99),Z2833,Z2833⟩⟩,⟨⟨Z894,Z3878,(R Z7780 u99 99),Z894⟩,⟨(R u96 Z1557 96),Z5144,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z6022,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3052,(R Z6839 u99 99),Z3052,Z3052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R Z3078 u52 52),(R Z6853 u99 99),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z921,Z3884,(R Z7790 u99 99),Z921⟩,⟨Z1572,Z5157,Z1572,Z1572⟩,⟨Z2306,Z6034,Z2306,Z2306⟩⟩,⟨⟨Z288,Z3254,(R Z7142 u99 99),Z288⟩,⟨Z1095,Z4648,Z1095,Z1095⟩,⟨Z1758,Z5298,Z1758,Z1758⟩,⟨(R u112 Z2430 112),Z6201,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u9 Z463 9),Z3500,Z7431,(R u9 Z463 9)⟩,⟨(R u32 Z1209 32),Z4851,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1962,Z5534,Z1962,Z1962⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6412,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z660,Z3704,(R Z7602 u99 99),Z660⟩,⟨(R u32 Z1419 32),Z4961,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5788,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2839 u115 115),Z6612,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z3131 u53 53) u57 57),Z6959,Z161⟩,⟨Z967,Z4096,Z967,Z967⟩,⟨(R u96 Z1605 96),Z5212,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2332,(R Z6068 u99 99),Z2332,Z2332⟩⟩,⟨⟨Z320,Z3326,Z7215,Z320⟩,⟨Z1129,Z4737,Z1129,Z1129⟩,⟨(R Z1843 u52 52),Z5388,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2469 48),Z6300,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z504,Z3531,Z7491,Z504⟩,⟨(R u96 Z1247 96),Z4884,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1990,Z5585,Z1990,Z1990⟩,⟨Z2750,Z6444,Z2750,Z2750⟩⟩,⟨⟨Z695,Z3763,Z7625,Z695⟩,⟨(R u96 Z1456 96),Z5013,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2168,Z5833,Z2168,Z2168⟩,⟨(R u116 Z2885 116),Z6676,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3164,(R Z7006 u99 99),(R Z190 u67 67)⟩,⟨(R u116 Z1022 116),Z4224,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u96 Z1643 96),Z5233,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),Z6120,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3380,(R Z7258 u99 99),(R Z348 u67 67)⟩,⟨Z1148,Z4758,Z1148,Z1148⟩,⟨Z1900,Z5462,Z1900,Z1900⟩,⟨(R u112 Z2487 112),Z6332,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z565,Z3614,(R Z7531 u99 99),Z565⟩,⟨(R u89 Z1339 89),Z4913,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R Z2025 u99 99),Z5692,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2776,Z6488,Z2776,Z2776⟩⟩,⟨⟨Z724,Z3831,(R Z7658 u99 99),Z724⟩,⟨Z1500,Z5058,Z1500,Z1500⟩,⟨Z2200,Z5870,Z2200,Z2200⟩,⟨Z2989,Z6718,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z262,Z3207,Z7099,Z262⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4512,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5266,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2389 112),Z6174,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z383,Z3452,Z7407,Z383⟩,⟨Z1187,Z4776,Z1187,Z1187⟩,⟨Z1932,Z5491,Z1932,Z1932⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6369,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z622,Z3656,Z7574,Z622⟩,⟨(R Z1385 u11 11),Z4930,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2064 112),Z5738,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u51 Z2804 51),(R Z6574 u99 99),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z774,Z3866,(R Z7739 u99 99),Z774⟩,⟨(R u32 Z1523 32),Z5093,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z5974,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u51 Z3016 51),(R Z6809 u99 99),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R u116 Z3087 116),Z6904,(R u65 Z65 65)⟩,⟨Z927,Z3984,(R Z7794 u99 99),Z927⟩,⟨(R u32 Z1576 32),Z5167,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2312,Z6045,Z2312,Z2312⟩⟩,⟨⟨Z292,Z3262,Z7190,Z292⟩,⟨Z1105,Z4688,Z1105,Z1105⟩,⟨Z1762,Z5306,Z1762,Z1762⟩,⟨(R u112 Z2434 112),Z6216,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z471,Z3512,(R Z7454 u99 99),Z471⟩,⟨(R u32 Z1218 32),Z4858,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1969,Z5557,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z6416 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z667 u73 73),Z3713,Z7607,(R Z667 u73 73)⟩,⟨(R u32 Z1426 32),Z4969,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,Z5801,Z2144,Z2144⟩,⟨(R Z2861 u52 52),Z6620,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩⟩,⟨⟨⟨Z178,Z3141,Z6964,Z178⟩,⟨Z989,Z4124,Z989,Z989⟩,⟨(R u32 Z1627 32),Z5216,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2338,Z6084,Z2338,Z2338⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3335,Z7220,(R (R Z326 u3 3) u5 5)⟩,⟨Z1134,Z4742,Z1134,Z1134⟩,⟨(R u116 Z1858 116),Z5422,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2474 112),Z6309,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z508 u73 73),Z3542,Z7496,(R Z508 u73 73)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4897,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z1996,Z5624,Z1996,Z1996⟩,⟨(R (R Z2757 u50 50) u53 53),Z6456,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z704,Z3813,Z7629,Z704⟩,⟨Z1466,Z5019,Z1466,Z1466⟩,⟨Z2172,Z5841,Z2172,Z2172⟩,⟨Z2959,Z6684,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3179,Z7038,(R u65 Z225 65)⟩,⟨(R u116 Z1028 116),Z4248,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1647 96),Z5242,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2361 48),(R Z6134 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z353,Z3393,(R Z7263 u99 99),Z353⟩,⟨Z1164,Z4762,Z1164,Z1164⟩,⟨Z1911,Z5475,Z1911,Z1911⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z6340,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩⟩,⟨⟨(R Z590 u11 11),Z3618,(R Z7536 u99 99),(R Z590 u11 11)⟩,⟨(R u89 Z1343 89),Z4917,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R Z2029 u99 99),Z5706,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2782,(R Z6536 u99 99),Z2782,Z2782⟩⟩,⟨⟨(R Z745 u11 11),Z3847,Z7663,(R Z745 u11 11)⟩,⟨(R u89 Z1505 89),Z5063,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u75 Z2225 75),Z5879,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z2993 u121 121),(R Z6739 u99 99),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3222,Z7104,(R (R Z270 u2 2) u5 5)⟩,⟨Z1072,Z4552,Z1072,Z1072⟩,⟨Z1723,Z5273,Z1723,Z1723⟩,⟨(R u48 Z2403 48),Z6181,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z392,Z3458,Z7415,Z392⟩,⟨Z1192,Z4780,Z1192,Z1192⟩,⟨Z1946,Z5497,Z1946,Z1946⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6384,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u9 Z630 9),Z3663,(R Z7588 u99 99),(R u9 Z630 9)⟩,⟨(R u89 Z1390 89),Z4934,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2071 112),Z5744,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2815,(R Z6584 u99 99),Z2815,Z2815⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3871,(R Z7772 u99 99),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1534 32),Z5103,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),(R Z5993 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3035,Z6815,Z3035,Z3035⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3105,Z6913,(R u65 Z69 65)⟩,⟨(R Z932 u81 81),Z4044,Z7825,(R Z932 u81 81)⟩,⟨(R u32 Z1581 32),Z5185,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2316,Z6052,Z2316,Z2316⟩⟩,⟨⟨Z296,(R u48 (R u32 Z3283 32) 48),Z7195,Z296⟩,⟨Z1119,Z4708,Z1119,Z1119⟩,⟨(R u51 Z1773 51),Z5312,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2456 48),Z6230,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z496,Z3519,(R Z7459 u99 99),Z496⟩,⟨(R u96 Z1232 96),Z4866,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1973,Z5562,Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z6423,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z676,Z3741,Z7611,Z676⟩,⟨Z1437,Z4981,Z1437,Z1437⟩,⟨Z2156,Z5811,Z2156,Z2156⟩,⟨(R Z2866 u52 52),Z6636,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩⟩,⟨⟨⟨Z182,(R Z3152 u121 121),Z6969,Z182⟩,⟨Z1010,Z4168,Z1010,Z1010⟩,⟨(R u32 Z1632 32),Z5221,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2342,Z6092,Z2342,Z2342⟩⟩,⟨⟨Z334,Z3352,Z7225,Z334⟩,⟨Z1140,Z4746,Z1140,Z1140⟩,⟨(R u116 Z1864 116),Z5436,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2478 112),(R Z6314 u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u75 Z545 75),Z3575,Z7500,(R u75 Z545 75)⟩,⟨Z1325,Z4904,Z1325,Z1325⟩,⟨Z2006,Z5646,Z2006,Z2006⟩,⟨Z2764,Z6465,Z2764,Z2764⟩⟩,⟨⟨Z714,Z3823,(R Z7643 u99 99),Z714⟩,⟨Z1481,Z5027,Z1481,Z1481⟩,⟨Z2182,Z5855,Z2182,Z2182⟩,⟨(R (R Z2968 u50 50) u57 57),Z6696,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3189,Z7052,(R u65 Z232 65)⟩,⟨(R u116 Z1034 116),Z4388,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u96 Z1651 96),Z5257,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),Z6149,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z359,Z3399,Z7274,Z359⟩,⟨Z1175,Z4767,Z1175,Z1175⟩,⟨Z1920,Z5479,Z1920,Z1920⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6348,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R u75 Z599 75),Z3633,Z7551,(R u75 Z599 75)⟩,⟨Z1350,Z4921,Z1350,Z1350⟩,⟨(R u48 Z2039 48),Z5721,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2786,Z6552,Z2786,Z2786⟩⟩,⟨⟨(R Z749 u11 11),Z3858,Z7682,(R Z749 u11 11)⟩,⟨(R u89 Z1509 89),Z5067,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u75 Z2234 75),Z5938,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z2997 u121 121),Z6757,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩⟩,⟨⟨⟨Z277,Z3234,(R Z7109 u99 99),Z277⟩,⟨Z1082,Z4596,Z1082,Z1082⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5281,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6185,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z403,Z3465,Z7420,Z403⟩,⟨Z1196,Z4804,Z1196,Z1196⟩,⟨Z1953,Z5502,Z1953,Z1953⟩,⟨(R u116 Z2671 116),Z6396,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z646,Z3670,Z7593,Z646⟩,⟨(R u89 Z1399 89),Z4942,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨Z2827,(R Z6592 u99 99),Z2827,Z2827⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3875,(R Z7777 u99 99),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1548 96),Z5139,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6014,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3049 u115 115) u121 121),Z6821,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3121,(R Z6937 u99 99),Z141⟩,⟨Z941,Z4068,Z941,Z941⟩,⟨(R u96 Z1601 96),Z5198,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,Z6062,Z2326,Z2326⟩⟩,⟨⟨Z300,(R u112 (R u96 Z3309 96) 112),Z7201,Z300⟩,⟨Z1125,Z4733,Z1125,Z1125⟩,⟨Z1819,Z5363,Z1819,Z1819⟩,⟨(R u48 Z2462 48),Z6296,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z500,Z3525,Z7464,Z500⟩,⟨(R u96 Z1241 96),Z4874,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,Z5579,Z1977,Z1977⟩,⟨Z2731,Z6436,Z2731,Z2731⟩⟩,⟨⟨Z680,Z3759,Z7616,Z680⟩,⟨(R u96 Z1446 96),Z5004,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2164,Z5815,Z2164,Z2164⟩,⟨(R u116 Z2873 116),Z6648,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩⟩,⟨⟨⟨Z186,(R Z3156 u121 121),(R Z7001 u99 99),Z186⟩,⟨Z1016,Z4200,Z1016,Z1016⟩,⟨(R u32 Z1637 32),Z5227,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2346,Z6110,Z2346,Z2346⟩⟩,⟨⟨Z341,Z3373,Z7231,Z341⟩,⟨Z1144,Z4753,Z1144,Z1144⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5454,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2482 112),Z6320,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3594,Z7509,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u89 Z1335 89),Z4908,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2018,Z5662,Z2018,Z2018⟩,⟨Z2771,Z6480,Z2771,Z2771⟩⟩,⟨⟨Z719,Z3827,(R Z7653 u99 99),Z719⟩,⟨Z1490,Z5050,Z1490,Z1490⟩,⟨Z2186,Z5864,Z2186,Z2186⟩,⟨Z2985,Z6705,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3193,(R Z7086 u99 99),(R u65 Z239 65)⟩,⟨Z1044,Z4408,Z1044,Z1044⟩,⟨(R u96 Z1655 96),Z5261,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),Z6160,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z378,Z3436,Z7398,Z378⟩,⟨Z1181,Z4771,Z1181,Z1181⟩,⟨Z1925,Z5484,Z1925,Z1925⟩,⟨(R u113 Z2556 113),Z6361,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z617,Z3641,(R Z7569 u99 99),Z617⟩,⟨Z1360,Z4926,Z1360,Z1360⟩,⟨(R u48 Z2048 48),Z5727,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z2794 51),Z6564,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z765,Z3862,(R Z7734 u99 99),Z765⟩,⟨Z1516,Z5071,Z1516,Z1516⟩,⟨(R u48 Z2249 48),Z5956,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3005,Z6781,Z3005,Z3005⟩⟩⟩,⟨⟨⟨Z284,Z3250,(R Z7137 u99 99),Z284⟩,⟨(R Z1090 u81 81),Z4628,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1753,Z5288,Z1753,Z1753⟩,⟨(R u48 Z2411 48),Z6194,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3491,Z7426,(R u9 (R u1 Z415 1) 9)⟩,⟨Z1200,Z4827,Z1200,Z1200⟩,⟨Z1957,Z5507,Z1957,Z1957⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6402,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z653,Z3683,(R Z7597 u99 99),Z653⟩,⟨(R u75 Z1403 75),Z4957,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5760,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2834 u115 115),(R Z6600 u99 99),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3879,(R Z7781 u99 99),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1558 96),Z5145,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z6026,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3056,(R Z6848 u99 99),Z3056,Z3056⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44376 ok44376)
