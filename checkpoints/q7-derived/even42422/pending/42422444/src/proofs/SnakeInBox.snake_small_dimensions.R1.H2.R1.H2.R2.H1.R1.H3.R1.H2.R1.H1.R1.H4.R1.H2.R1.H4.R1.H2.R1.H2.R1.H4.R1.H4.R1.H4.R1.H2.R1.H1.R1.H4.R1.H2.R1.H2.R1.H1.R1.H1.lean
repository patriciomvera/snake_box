import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s34429 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 7822320286348798918672) (lf 137447141425174) (lf 1122313)) (node (lf 34637770743823) (lf 9298239971626505338924) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323589) (lf 141300532297750) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 9224434961141814099976) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97316511015049) (lf 7600770212876601507868) (lf 882795692421578788) (lf 97316511015049)) (node (lf 34638307581975) (lf 9298077849736501100602) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033618231379) (lf 891803996489564198) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555109834932) (lf 1071933684510769164) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 52228882882575) (lf 8855419025868775440412) (lf 882798990956462122) (lf 52228882882575)) (node (lf 4228341791) (lf 9298140915524447191126) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 1126008769299300422) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056881) (lf 909805195557945358) (lf 1056881) (lf 1056881))) (node (node (lf 128105521160329) (lf 7895990182247599030312) (lf 8781695123058330501190) (lf 128105521160329)) (node (lf 126458200178887) (lf 1157552656979132428) (lf 126458200178887) (lf 126458200178887)) (node (lf 1810593) (lf 8781289765007005958152) (lf 1810593) (lf 1810593)) (node (lf 3441009) (lf 108859570569236) (lf 3441009) (lf 3441009)))) (node (node (node (lf 900812294652559497) (lf 6862891440528599253016) (lf 1125990074983677978) (lf 900812294652559497)) (node (lf 131404458746027) (lf 8855355985369596788782) (lf 131404458746027) (lf 131404458746027)) (node (lf 43435743043599) (lf 93469293232154) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438094895) (lf 1062926485121302540) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447000599) (lf 6641602571436743295004) (lf 1062939679261343780) (lf 47832447000599)) (node (lf 8120639513) (lf 8043699260418551283784) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 882798996258062378) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070709319761976) (lf 891790796242714638) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1319057) (lf 8855211861385427648542) (lf 1071950177185185834) (lf 1319057)) (node (lf 516157) (lf 141300800765985) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 141300801126474) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 9224443971639603740686) (lf 3408153) (lf 3408153))) (node (node (lf 11678351531) (lf 9371864816135868874792) (lf 8781713139655863271498) (lf 11678351531)) (node (lf 119310502125765) (lf 765700456868823054) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876165) (lf 74774709714952) (lf 1876165) (lf 1876165)) (node (lf 3416479) (lf 137447141720084) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112161729937549) (lf 7895963151853741735960) (lf 1062957271447273498) (lf 112161729937549)) (node (lf 3288670225) (lf 9298276001523035996206) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 17247944730) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788341934) (lf 7305649320498383061004) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118759605141657) (lf 6862999529118679597084) (lf 8707628905994274553894) (lf 118759605141657)) (node (lf 11585104751533025091626) (lf 9298086866831360507980) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14497276102) (lf 93466407551009) (lf 14497276102) (lf 14497276102)) (node (lf 140204578660539) (lf 7231862345302922264590) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100617059377319) (lf 7600896314765679738910) (lf 9224263857341322543172) (lf 100617059377319)) (node (lf 2105533) (lf 88519813513224) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 137447611514962) (lf 6376087583) (lf 6376087583)) (node (lf 3506479) (lf 891802890870751252) (lf 3506479) (lf 3506479))) (node (node (lf 59927477723149) (lf 7527055302971760164908) (lf 1071984262582747240) (lf 59927477723149)) (node (lf 1663051) (lf 88520216461326) (lf 1663051) (lf 1663051)) (node (lf 61579698176040) (lf 747672310437429256) (lf 61579698176040) (lf 61579698176040)) (node (lf 5829873768000938803216) (lf 1062940778772611094) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 95668115996815) (lf 7896134288639582126104) (lf 129750291808282) (lf 95668115996815)) (node (lf 1532087) (lf 9371900852629469298742) (lf 1532087) (lf 1532087)) (node (lf 5436448841) (lf 1157552658589745188) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107210014896) (lf 7305793435686459179020) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 51129237069837) (lf 7527172387765978988572) (lf 8707773021182350671910) (lf 51129237069837)) (node (lf 4094074909) (lf 9371909873022863589454) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 141300398473284) (lf 16711885013) (lf 16711885013)) (node (lf 16980484317) (lf 765690007481827342) (lf 16980484317) (lf 16980484317))) (node (node (lf 57727112241161) (lf 8855364983772758523934) (lf 8781713136357328388164) (lf 57727112241161)) (node (lf 125358017413317) (lf 738678858970333196) (lf 125358017413317) (lf 125358017413317)) (node (lf 778333) (lf 141303217045614) (lf 778333) (lf 778333)) (node (lf 3457357) (lf 891806189405683732) (lf 3457357) (lf 3457357))) (node (node (lf 130304812884133) (lf 9298059827641410191404) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 127554154201108) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 8707754990291166740488) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 7895963147455695224848) (lf 1071964470836232214) (lf 7895963147455695224848) (lf 7895963147455695224848))))) (node (node (node (node (lf 40134926082057) (lf 9371864802941729341456) (lf 129750291808278) (lf 40134926082057)) (node (lf 61026049777679) (lf 7896026214343152943150) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 8657715222) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 6051171644292049518604) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638256168252850312) (lf 8855148809891132719132) (lf 882795694837497892) (lf 7674638256168252850312)) (node (lf 11437512784544570728470) (lf 9371873833230728282170) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 49483795300435) (lf 91264968343585) (lf 49483795300435) (lf 49483795300435)) (node (lf 8523817079) (lf 8781695091172493295628) (lf 8523817079) (lf 8523817079))) (node (node (lf 104464343359630) (lf 9372026939125384740892) (lf 882798993372381226) (lf 104464343359630)) (node (lf 4228243487) (lf 9372026971011221946454) (lf 4228243487) (lf 4228243487)) (node (lf 137453853442267) (lf 111061479604298) (lf 137453853442267) (lf 137453853442267)) (node (lf 2105585) (lf 9224281842053018107918) (lf 2105585) (lf 2105585))) (node (node (lf 8560118005452542083208) (lf 7896026211044618059816) (lf 9224434995226674561094) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 1071945231396356108) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 747672307484491784) (lf 2105553) (lf 2105553)) (node (lf 3539313) (lf 1062960569982205972) (lf 3539313) (lf 3539313)))) (node (node (node (lf 42334217707533) (lf 9371648634557661675544) (lf 91264968343578) (lf 42334217707533)) (node (lf 7010555477762724118670) (lf 8855364992568851546158) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61029271330887) (lf 108862456250394) (lf 61029271330887) (lf 61029271330887)) (node (lf 69276682272814) (lf 909804095509020684) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 47282624069655) (lf 7822194192156302082076) (lf 8781695104366632828964) (lf 47282624069655)) (node (lf 16711622839) (lf 9150512912042392404040) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 909820594022334506) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058409375531192) (lf 765690004797308942) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 3489988645) (lf 7895990176750040891422) (lf 8781695107665167712298) (lf 3489988645)) (node (lf 499761) (lf 725157614459142152) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 127554154201170) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 5503107092) (lf 3522841) (lf 3522841))) (node (node (lf 26941055131685) (lf 9298086847040151207976) (lf 1062977062656868434) (lf 26941055131685)) (node (lf 119310502125705) (lf 1157532865903755278) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 1062924286098096136) (lf 15638257863) (lf 15638257863)) (node (lf 3539325) (lf 882795691481792534) (lf 3539325) (lf 3539325)))) (node (node (node (lf 25840603766799) (lf 7600842268271616311320) (lf 108857154650138) (lf 25840603766799)) (node (lf 11879702697) (lf 8043744285419708792884) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491847) (lf 1157516374705487908) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 738667312621846540) (lf 1974385) (lf 1974385))) (node (node (lf 50029859676187) (lf 7896026204447548293148) (lf 7305793449980110340134) (lf 50029859676187)) (node (lf 16845873339) (lf 8855419052257054507084) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 891820489163980868) (lf 8120901719) (lf 8120901719)) (node (lf 138555311210682) (lf 8560027918612425900046) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 100067236446375) (lf 8855274911780210950174) (lf 8781560013969997512772) (lf 100067236446375)) (node (lf 1450145) (lf 1062938031873163272) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 1157555961688080488) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 1062939679260966932) (lf 3359035) (lf 3359035))) (node (node (lf 97318390292621) (lf 9297942734051098345516) (lf 1126030756914577518) (lf 97318390292621)) (node (lf 6040420427) (lf 10804740116) (lf 6040420427) (lf 6040420427)) (node (lf 136904835915977) (lf 7453250292487068925960) (lf 136904835915977) (lf 136904835915977)) (node (lf 7379400270195359711248) (lf 882798990016725014) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 113261375897743) (lf 8855419023669752184856) (lf 747687703600218148) (lf 113261375897743)) (node (lf 33538661720085) (lf 9298122883533751631926) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436416017) (lf 1157555957124677668) (lf 5436416017) (lf 5436416017)) (node (lf 1007735) (lf 882782500697964556) (lf 1007735) (lf 1007735))) (node (node (lf 120957017759884) (lf 8043681221830785957916) (lf 1062940778772971558) (lf 120957017759884)) (node (lf 8389107741) (lf 9371927887421373104206) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 1157536168196784198) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 765690009897746446) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 89464347826477860678582280) (lf 8855392005370522796062) (lf 9224444001326417690692) (lf 89464347826477860678582280)) (node (lf 47834058006599) (lf 765700456734605324) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 141304022384758) (lf 1056857) (lf 1056857)) (node (lf 3457359) (lf 1062942977795899412) (lf 3457359) (lf 3457359))) (node (node (lf 8707655931444491223180) (lf 9150503889449974857772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59929625468997) (lf 141303082745876) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 8560199052099731406856) (lf 1941613) (lf 1941613)) (node (lf 7600833256674315042832) (lf 108857154650134) (lf 7600833256674315042832) (lf 7600833256674315042832))))) (node (node (node (node (lf 39585103151113) (lf 7896161305839299887120) (lf 137447141720086) (lf 39585103151113)) (node (lf 97318524510351) (lf 9297996778346138517550) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 130852689133590) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399366828) (lf 8559928838321111941132) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 46732801155093) (lf 6862945485923151052828) (lf 8707755005684329529380) (lf 46732801155093)) (node (lf 3825655861) (lf 9298122885732774887482) (lf 3825655861) (lf 3825655861)) (node (lf 51132995625029) (lf 1044926383820439590) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827109511223) (lf 9224434963340837355532) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1318945) (lf 6862945487022662680606) (lf 891806192627138602) (lf 1318945)) (node (lf 12819325087) (lf 9298276037806919712880) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 1157552661139882058) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 78073245089806) (lf 3514795) (lf 3514795))) (node (node (lf 32438747504683) (lf 9371783751342576058408) (lf 1044946171204354122) (lf 32438747504683)) (node (lf 57729259986953) (lf 1157562552583929868) (lf 57729259986953) (lf 57729259986953)) (node (lf 1884388) (lf 74772293779464) (lf 1884388) (lf 1884388)) (node (lf 3408249) (lf 130849266352148) (lf 3408249) (lf 3408249)))) (node (node (node (lf 41784394776589) (lf 7379409281792660979736) (lf 909820588183601178) (lf 41784394776589)) (node (lf 8781505959783715618958) (lf 8855392014166615818286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 10805198874) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 76973732970508) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 31337759301653) (lf 9297933718055750565916) (lf 1062939679932645412) (lf 31337759301653)) (node (lf 12416524441) (lf 8855401035659521736776) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 93467146076202) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979451) (lf 78073244598286) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125355869667493) (lf 8043591150937750011934) (lf 1071950177722286122) (lf 125355869667493)) (node (lf 1564861) (lf 747686057956655112) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 141303082745938) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 90162369609748) (lf 3359007) (lf 3359007))) (node (node (lf 24741897609229) (lf 9298122875837170237480) (lf 1071986461069115474) (lf 24741897609229)) (node (lf 128107668906181) (lf 88520216166414) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 7305649318299359805448) (lf 15503777959) (lf 15503777959)) (node (lf 3441023) (lf 1062939679260966934) (lf 3441023) (lf 3441023)))) (node (node (node (lf 25290780835855) (lf 8855256894083166552088) (lf 111058593857562) (lf 25290780835855)) (node (lf 11879686289) (lf 8043618185729653817398) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 891802896977936420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991998988336) (lf 747674509460684812) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 49480036745243) (lf 7527109337371195686940) (lf 8707745999584586399782) (lf 49480036745243)) (node (lf 138001528610987) (lf 9372026965513663807564) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 141300398178372) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227553852) (lf 9224110705267177717774) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 126456052433063) (lf 7600959365160463040542) (lf 1062957271447388228) (lf 126456052433063)) (node (lf 1613893) (lf 1125988426656464904) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 1157562558757945448) (lf 17114587355) (lf 17114587355)) (node (lf 3440961) (lf 765703198936973332) (lf 3440961) (lf 3440961))) (node (node (lf 130303739125925) (lf 9371765739143089799212) (lf 130303739125925) (lf 130303739125925)) (node (lf 13826097355) (lf 93469293232148) (lf 13826097355) (lf 13826097355)) (node (lf 136904835899561) (lf 7305793433487435923464) (lf 136904835899561) (lf 136904835899561)) (node (lf 6346391609265000529936) (lf 1044928579017981974) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 26939175837705) (lf 6198817663272125448220) (lf 7305676355290286866468) (lf 26939175837705)) (node (lf 1515701) (lf 9298140897932261146678) (lf 1515701) (lf 1515701)) (node (lf 16174948559) (lf 141298250989604) (lf 16174948559) (lf 16174948559)) (node (lf 16980582613) (lf 8707754992490189996044) (lf 16980582613) (lf 16980582613))) (node (node (lf 1302559) (lf 7896125283639350624284) (lf 1044926380934758438) (lf 1302559)) (node (lf 16980091067) (lf 9372062995410194464846) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 1157552660871446598) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153061709118554334) (lf 8560172033800502018062) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 92919941079177) (lf 8855419026968287068190) (lf 8781560015069509140550) (lf 92919941079177)) (node (lf 5771952199) (lf 891801246301208588) (lf 5771952199) (lf 5771952199)) (node (lf 1827037) (lf 8559919828922833928200) (lf 1827037) (lf 1827037)) (node (lf 3375457) (lf 909834881834975252) (lf 3375457) (lf 3375457))) (node (node (lf 1433647) (lf 8855364991469339918380) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 8658010132) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1044909887320637448) (lf 68726792233005) (lf 68726792233005)) (node (lf 7527055287578597376016) (lf 111056177938454) (lf 7527055287578597376016) (lf 7527055287578597376016))))) (node (node (node (node (lf 92369178460297) (lf 9372062961325334003728) (lf 90165456699418) (lf 92369178460297)) (node (lf 105015105904807) (lf 8855337970971087274030) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523139655) (lf 137449758998550) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 9224011624975863758860) (lf 1957999) (lf 1957999))) (node (node (lf 46182978224149) (lf 7895963154052764991516) (lf 8560199067492894195748) (lf 46182978224149)) (node (lf 3825639449) (lf 9298140900131284402234) (lf 3825639449) (lf 3825639449)) (node (lf 51132995510293) (lf 1157555957258895398) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 78066802130958) (lf 2039929) (lf 2039929))) (node (node (lf 270353) (lf 7527046288075924013086) (lf 8781559999676346351658) (lf 270353)) (node (lf 17114325175) (lf 88520082333708) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 1157555959674814538) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 9224416950041839468558) (lf 3457297) (lf 3457297))) (node (node (lf 3892674603) (lf 9298059825442386935848) (lf 1126010965704982602) (lf 3892674603)) (node (lf 99135754527527676485877828) (lf 141296773840910) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 882780298318888968) (lf 15638241445) (lf 15638241445)) (node (lf 3506553) (lf 127551268519956) (lf 3506553) (lf 3506553)))) (node (node (node (lf 112711552868493) (lf 8043492068447412797464) (lf 891820483057057818) (lf 112711552868493)) (node (lf 3288719401) (lf 8855419035764380090414) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 129753177489434) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452463) (lf 1062926485121351692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84628054252200188107194376) (lf 7527055294175667142684) (lf 7231889380094826070054) (lf 84628054252200188107194376)) (node (lf 33539064422427) (lf 9298276015816687157320) (lf 33539064422427) (lf 33539064422427)) (node (lf 65426780905495) (lf 1062942981353209898) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523833403) (lf 1071934784021938190) (lf 8523833403) (lf 8523833403))) (node (node (lf 30239724216359) (lf 9150404802561591132190) (lf 8560181070686570725444) (lf 30239724216359)) (node (lf 2105535) (lf 909815644542287880) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 10805493842) (lf 16980353181) (lf 16980353181)) (node (lf 3391789) (lf 7919058964) (lf 3391789) (lf 3391789))) (node (node (lf 59926672416805) (lf 9372026945722454507560) (lf 1126030756914511954) (lf 59926672416805)) (node (lf 8560262142083443769540) (lf 1157552657113350158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 8707601867903835865096) (lf 66528037642281) (lf 66528037642281)) (node (lf 6420151563962208682000) (lf 765703198936973334) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 96217938927759) (lf 7896107267041817853976) (lf 7919517722) (lf 96217938927759)) (node (lf 16174686353) (lf 9371864823832450269238) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 90170758676516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 7305676342096147333132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15944730714125) (lf 8855274910680699322396) (lf 891803991187963942) (lf 15944730714125)) (node (lf 4094124077) (lf 8043744299713359953998) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 1157554859760517188) (lf 14564384969) (lf 14564384969)) (node (lf 16980599021) (lf 9224119712466432475150) (lf 16980599021) (lf 16980599021))) (node (node (lf 22542605918217) (lf 8043699237328807100446) (lf 8707908145663846449220) (lf 22542605918217)) (node (lf 5637767237) (lf 141296639590412) (lf 5637767237) (lf 5637767237)) (node (lf 14967038111) (lf 141303082827884) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 1071947978161569812) (lf 3547567) (lf 3547567))) (node (node (lf 97318390243469) (lf 9297996777246626889772) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 111061479538708) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789159081) (lf 8781532959386884407304) (lf 132506789159081) (lf 132506789159081)) (node (lf 7895918111459421437968) (lf 909834881834975254) (lf 7895918111459421437968) (lf 7895918111459421437968)))) (node (node (node (lf 82209907429036952849072136) (lf 6715326497336932417564) (lf 8781415881189735350308) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 7527172404258653405242) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 1157518573862993958) (lf 14027432081) (lf 14027432081)) (node (lf 16980418741) (lf 909804098462236684) (lf 16980418741) (lf 16980418741))) (node (node (lf 34636696870927) (lf 8043735265026314502172) (lf 9224443984833743274022) (lf 34636696870927)) (node (lf 16980091053) (lf 9372026969911710318676) (lf 16980091053) (lf 16980091053)) (node (lf 50033349713947) (lf 1157555959406379078) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 7453376396575170412558) (lf 2105473) (lf 2105473))) (node (node (lf 128104447402121) (lf 9372026940224896368670) (lf 1071965570347974726) (lf 128104447402121)) (node (lf 127008023109831) (lf 88520081948684) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826977) (lf 6272532570977943535624) (lf 1826977) (lf 1826977)) (node (lf 3490145) (lf 909835981346619412) (lf 3490145) (lf 3490145))) (node (node (lf 61026184060943) (lf 8855401020266358947884) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 93467145748502) (lf 130305886871749) (lf 130305886871749)) (node (lf 558507933760585772) (lf 1125974681821265928) (lf 558507933760585772) (lf 558507933760585772)) (node (lf 9371765723749927010320) (lf 127550328815638) (lf 9371765723749927010320) (lf 9371765723749927010320)))))) (node (node (node (node (node (lf 22541666230281) (lf 8043681215233716191248) (lf 1062977062656868374) (lf 22541666230281)) (node (lf 61026049810447) (lf 9372026947921477763116) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323533) (lf 111061479538710) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 1071931486024613896) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697059465) (lf 7822131141761518780444) (lf 8560172045895129923620) (lf 114908697059465)) (node (lf 65425170161687) (lf 7896134307331279798330) (lf 65425170161687) (lf 65425170161687)) (node (lf 5839167571) (lf 1157533967026012198) (lf 5839167571) (lf 5839167571)) (node (lf 136354744402100) (lf 76973733462028) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 52231030431767) (lf 9150566931048665137180) (lf 8560172049193664806954) (lf 52231030431767)) (node (lf 8523341883) (lf 9371927891819419615318) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 1126008767151816774) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105599) (lf 8560199055398266290190) (lf 2105599) (lf 2105599))) (node (node (lf 6789194545579406164104) (lf 8855220874082240544808) (lf 1044943973120802886) (lf 6789194545579406164104)) (node (lf 1646665) (lf 1062926485121409036) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 639585921796259848) (lf 1777873) (lf 1777873)) (node (lf 3457393) (lf 1126008766681628692) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1155085) (lf 7379400274593406222360) (lf 765703198936973338) (lf 1155085)) (node (lf 131403384971407) (lf 9298077843139431333934) (lf 131403384971407) (lf 131403384971407)) (node (lf 61029271330891) (lf 141298653020186) (lf 61029271330891) (lf 61029271330891)) (node (lf 69276749652046) (lf 76973732954124) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 47832447049751) (lf 6862963500321660567580) (lf 1071946878650302500) (lf 47832447049751)) (node (lf 12416639157) (lf 9298077857433082495048) (lf 12416639157) (lf 12416639157)) (node (lf 120960776315076) (lf 1157532867782803498) (lf 120960776315076) (lf 120960776315076)) (node (lf 16712016089) (lf 78070828662798) (lf 16712016089) (lf 16712016089))) (node (node (lf 1351717) (lf 6715398556030482104350) (lf 93466407878698) (lf 1351717)) (node (lf 516153) (lf 141303082745889) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 1126010968322555978) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 1125977980356444174) (lf 3424537) (lf 3424537))) (node (node (lf 12483657899) (lf 7896134297435675148328) (lf 1062960570653573194) (lf 12483657899)) (node (lf 128106595147973) (lf 1157518572252381198) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876133) (lf 882780298318921736) (lf 1876133) (lf 1876133)) (node (lf 3441021) (lf 107756703137814) (lf 3441021) (lf 3441021)))) (node (node (node (lf 112161730035853) (lf 8043537104443686584344) (lf 1071964470836232218) (lf 112161730035853)) (node (lf 7583703081) (lf 9372062977818008420398) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491851) (lf 137449758998554) (lf 131406606491851) (lf 131406606491851)) (node (lf 1080995317645164718) (lf 738667310205927436) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 972878685320454280) (lf 8043591149838238384156) (lf 8781415882289246978086) (lf 972878685320454280)) (node (lf 11585104751533025091610) (lf 8855392030659290234956) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122060287959238) (lf 93469293854762) (lf 122060287959238) (lf 122060287959238)) (node (lf 139654890217690) (lf 7305649321597894688782) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 127005338443943) (lf 7822257243650597011486) (lf 909834882371895364) (lf 127005338443943)) (node (lf 1515697) (lf 74775448403976) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 141304022384722) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 909817289648668692) (lf 3424565) (lf 3424565))) (node (node (lf 90673421238059478307651596) (lf 7600842279266732589100) (lf 1126027458379694184) (lf 90673421238059478307651596)) (node (lf 50033081294923) (lf 141296774594574) (lf 50033081294923) (lf 50033081294923)) (node (lf 65977744687144) (lf 8781397851398063046664) (lf 65977744687144) (lf 65977744687144)) (node (lf 6198808649475800924176) (lf 1071947978161569814) (lf 6198808649475800924176) (lf 6198808649475800924176)))) (node (node (node (lf 113260302041231) (lf 8043744270026546003992) (lf 130849803452442) (lf 113260302041231)) (node (lf 12483739828) (lf 8043744286519220420662) (lf 12483739828) (lf 12483739828)) (node (lf 7583965261) (lf 1062939679260966945) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107209818288) (lf 882782498282045452) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 85837127663781805736280076) (lf 7600959364060951412764) (lf 909818392113397798) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 8855419053356566134862) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 1126007669787672644) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513899808129212) (lf 8560054940210190172174) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727649128485) (lf 9150512888952648220702) (lf 1062957272118689860) (lf 57727649128485)) (node (lf 125358554284229) (lf 738667313360044044) (lf 125358554284229) (lf 125358554284229)) (node (lf 778321) (lf 1126030759531855982) (lf 778321) (lf 778321)) (node (lf 3490125) (lf 909820588183601172) (lf 3490125) (lf 3490125))) (node (node (lf 130303739076749) (lf 7600977387255553949740) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625469003) (lf 127552006717460) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150634525732254580904) (lf 891787500929466376) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 9297915697060171284496) (lf 107760058925078) (lf 9297915697060171284496) (lf 9297915697060171284496))))) (node (node (node (node (lf 21991843299337) (lf 7822347307946563190800) (lf 1126029657402867734) (lf 21991843299337)) (node (lf 61027123585039) (lf 9150404811357684154414) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707854109071898132676) (lf 17247649814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 6272532573176966791180) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638256168252833928) (lf 9150296715071022415900) (lf 9224254832549881741348) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 8043735281518988918842) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 91270270304294) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 1044912087283597324) (lf 8121147479) (lf 8121147479))) (node (node (lf 122056529404046) (lf 9372062967922403770396) (lf 891806190211219498) (lf 122056529404046)) (node (lf 8523341855) (lf 9372062999808240975958) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051466) (lf 111059332120650) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3416479) (lf 1044913185855520782) (lf 3416479) (lf 3416479))) (node (node (lf 8560118009301034123400) (lf 8043600163634562908200) (lf 1071965570885075014) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 1157555955514064908) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 882780298318872584) (lf 1712289) (lf 1712289)) (node (lf 3359091) (lf 111058593857556) (lf 3359091) (lf 3359091)))) (node (node (node (lf 42334217805837) (lf 6198817661073102192664) (lf 91267384262682) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 9150512897748741242926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 141300532297754) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203907735783) (lf 76971317051404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47282624118807) (lf 7895981168451274506268) (lf 1044925281423130660) (lf 47282624118807)) (node (lf 12416622761) (lf 9371873840927309676616) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254295) (lf 1157536166317735978) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056315) (lf 891790796242731022) (lf 2056315) (lf 2056315))) (node (node (lf 3490021413) (lf 8043564129339985739806) (lf 1044928579958013994) (lf 3490021413)) (node (lf 466993) (lf 88519813005320) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 127552006717522) (lf 16980353243) (lf 16980353243)) (node (lf 3375389) (lf 127550328324116) (lf 3375389) (lf 3375389))) (node (node (lf 26941055131661) (lf 9298113868637915480104) (lf 1071984262045827154) (lf 26941055131661)) (node (lf 128106595147913) (lf 891801246435426318) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 74774709747720) (lf 15638257831) (lf 15638257831)) (node (lf 3359103) (lf 891802890870751254) (lf 3359103) (lf 3359103)))) (node (node (node (lf 43432789811215) (lf 7895990173451506008088) (lf 108859570569242) (lf 43432789811215)) (node (lf 11879702673) (lf 9372026952319524274228) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 1157518573728776228) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856946281) (lf 6272640659568023879692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50031738724379) (lf 8043600157037493141532) (lf 7453367402570055188518) (lf 50031738724379)) (node (lf 138001394393259) (lf 9298140910026889052236) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385289) (lf 909834887673495620) (lf 5973385289) (lf 5973385289)) (node (lf 139654822838458) (lf 8707601871202370748430) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1035927981531660455) (lf 9150422816960100646942) (lf 909834884787814468) (lf 1035927981531660455)) (node (lf 2105521) (lf 1157554855733985288) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 127554154315880) (lf 8523603999) (lf 8523603999)) (node (lf 3391803) (lf 1071946878649925652) (lf 3391803) (lf 3391803))) (node (node (lf 130304007577771) (lf 9371729710346070769708) (lf 130304007577771) (lf 130304007577771)) (node (lf 6040436811) (lf 90170758299668) (lf 6040436811) (lf 6040436811)) (node (lf 136904835915945) (lf 765686708946944008) (lf 136904835915945) (lf 136904835915945)) (node (lf 7600761199080276983824) (lf 891806189405683734) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 1187857) (lf 9371927857734559154200) (lf 8781397866791225835556) (lf 1187857)) (node (lf 1387141674337476628) (lf 9371909859828724056118) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 7583965201) (lf 90167872618529) (lf 7583965201) (lf 7583965201)) (node (lf 974931) (lf 7453376395475658784780) (lf 974931) (lf 974931))) (node (node (lf 120958896832669) (lf 8855337961075482624028) (lf 1071947978161930278) (lf 120958896832669)) (node (lf 12685107381) (lf 9150666037728258162766) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 108862456348742) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 7305793436785970806798) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 89464347826477860678565896) (lf 8043744273325080887326) (lf 1126007667170394180) (lf 89464347826477860678565896)) (node (lf 47284235075655) (lf 1157518572118163468) (lf 47284235075655) (lf 47284235075655)) (node (lf 729121) (lf 5239505895649074839560) (lf 729121) (lf 729121)) (node (lf 3391829) (lf 1071950177184858132) (lf 3391829) (lf 3391829))) (node (node (lf 8707709976289488486540) (lf 9371864818334892130348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 130852689133588) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 8781559980984648679432) (lf 68727060930637) (lf 68727060930637)) (node (lf 8043555114444149587984) (lf 1044943972181000214) (lf 8043555114444149587984) (lf 8043555114444149587984))))) (node (node (node (node (lf 110511187435657) (lf 9298113855443775946768) (lf 765702099425329178) (lf 110511187435657)) (node (lf 131403519221931) (lf 9371783754641110941742) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854107422429315212) (lf 141303216979990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994217999302828) (lf 8707502790911056789516) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46732801187861) (lf 7379454319987958022172) (lf 891802894092255268) (lf 46732801187861)) (node (lf 3825655849) (lf 9371909862027747311674) (lf 3825655849) (lf 3825655849)) (node (lf 51132995624981) (lf 1157552658723962918) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440148023) (lf 1071933685047869452) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270367) (lf 7895963155152276619294) (lf 9224263843047671382058) (lf 270367)) (node (lf 17114325179) (lf 9372063014101892137072) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 1062960573539254346) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1125977980356149262) (lf 3547567) (lf 3547567))) (node (node (lf 31888924573739) (lf 7600959370658021179432) (lf 1062960569982271562) (lf 31888924573739)) (node (lf 57730333745221) (lf 88520215658510) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 1044909887320129544) (lf 15906709733) (lf 15906709733)) (node (lf 3424633) (lf 7919517716) (lf 3424633) (lf 3424633)))) (node (node (node (lf 41784394874893) (lf 7600770210677578252312) (lf 93463991631898) (lf 41784394874893)) (node (lf 8781505959233624260750) (lf 8855401021365870575662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 17247649818) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 738667307118837772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48929945346069) (lf 9371720694350722990108) (lf 1071946879187402788) (lf 48929945346069)) (node (lf 16711622825) (lf 9150548940839411433544) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 141298653347882) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615707) (lf 1125977980355657742) (lf 8389615707) (lf 8389615707))) (node (node (lf 125356406538405) (lf 7379517371482252951582) (lf 1125993373519233066) (lf 125356406538405)) (node (lf 1564857) (lf 765700456466169864) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 130852689133650) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 5503139860) (lf 3490079) (lf 3490079))) (node (node (lf 59926403964965) (lf 9371909852132142661672) (lf 129750291808338) (lf 59926403964965)) (node (lf 119310502109321) (lf 78073983287310) (lf 119310502109321) (lf 119310502109321)) (node (lf 1071984270166769830) (lf 7453223270889304653832) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3506559) (lf 1071946878649925654) (lf 3506559) (lf 3506559)))) (node (node (node (lf 42882966880271) (lf 9150404799263056248856) (lf 127550328815642) (lf 42882966880271)) (node (lf 16174686381) (lf 9297996782744185028662) (lf 16174686381) (lf 16174686381)) (node (lf 8781587041621250719886) (lf 1157533966891794468) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279995991730552880) (lf 8707610877302113878028) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 49481915793435) (lf 7600896313666168111132) (lf 8781532975879558823974) (lf 49481915793435)) (node (lf 16845856939) (lf 9298276018015710412876) (lf 16845856939) (lf 16845856939)) (node (lf 5973286937) (lf 1044942876494856260) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227422780) (lf 7231871352502177021966) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1384489) (lf 7896107270340352737310) (lf 1071964470836346948) (lf 1384489)) (node (lf 46734412161093) (lf 725157614727577612) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 1071986464491683948) (lf 14967070879) (lf 14967070879)) (node (lf 3473729) (lf 91264968343572) (lf 3473729) (lf 3473729))) (node (node (lf 103915460059277) (lf 7379535393577343860780) (lf 103915460059277) (lf 103915460059277)) (node (lf 14631403723) (lf 107762944606228) (lf 14631403723) (lf 14631403723)) (node (lf 128108474212521) (lf 7453367386077380771848) (lf 128108474212521) (lf 128108474212521)) (node (lf 6862900443329807499280) (lf 1071950177184858134) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 44531361882121) (lf 6346391615862070296604) (lf 765702102109732900) (lf 44531361882121)) (node (lf 1548469) (lf 9372026953419035902006) (lf 1548469) (lf 1548469)) (node (lf 14027448465) (lf 1125990077601628196) (lf 14027448465) (lf 14027448465)) (node (lf 16980582581) (lf 891789699952721932) (lf 16980582581) (lf 16980582581))) (node (node (lf 17044242358287) (lf 8043699236229295472668) (lf 1062940779444273190) (lf 17044242358287)) (node (lf 12685058221) (lf 8855401042256591503444) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905947) (lf 1062958374515998790) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061709118423230) (lf 8781532962685419290638) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 128104447402149) (lf 9150566932148176764958) (lf 909835984299442246) (lf 128104447402149)) (node (lf 5772001351) (lf 909815644810723340) (lf 5772001351) (lf 5772001351)) (node (lf 1827033) (lf 8781280757807751200776) (lf 1827033) (lf 1827033)) (node (lf 3408225) (lf 107757643005972) (lf 3408225) (lf 3408225))) (node (node (lf 26941189349391) (lf 9298086849239174463532) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323595) (lf 137449758998548) (lf 130306155323595) (lf 130306155323595)) (node (lf 68177238007884) (lf 1062924286098554888) (lf 68177238007884) (lf 68177238007884)) (node (lf 7600842263873569800208) (lf 1044946171204288534) (lf 7600842263873569800208) (lf 7600842263873569800208))))) (node (node (node (node (lf 109961364504713) (lf 9372080975723843518480) (lf 1044925280483049498) (lf 109961364504713)) (node (lf 96218744414351) (lf 9150485876150976970798) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 141304022384662) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574799) (lf 76967290503180) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46182978256917) (lf 8043537106642709839900) (lf 909817292601770020) (lf 46182978256917)) (node (lf 8120639541) (lf 9371927876426256826426) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429731860) (lf 91270270599206) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66528440295481) (lf 78067070566414) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319071) (lf 7600833264370896437278) (lf 909820591136653354) (lf 1319071)) (node (lf 12819226783) (lf 88520216551438) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 111058593857569) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 1062927585304739854) (lf 3490065) (lf 3490065))) (node (node (lf 3892690987) (lf 9371846801737359360040) (lf 8707908148962381332554) (lf 3892690987)) (node (lf 99135754527527676485877768) (lf 738678859104550926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941733) (lf 909801896485765128) (lf 1941733) (lf 1941733)) (node (lf 3539321) (lf 129750291808276) (lf 3539321) (lf 3539321)))) (node (node (node (lf 112711552966797) (lf 8855148807692109463576) (lf 909834881834975258) (lf 112711552966797)) (node (lf 3288719377) (lf 9371927869829187059758) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 141303082745882) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407143362735) (lf 76973733003276) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 119309428007049) (lf 7600842270470639566876) (lf 7305676356389798494246) (lf 119309428007049)) (node (lf 34638576050203) (lf 9372062992111659581512) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060287959238) (lf 1157554858015686698) (lf 122060287959238) (lf 122060287959238)) (node (lf 69827243499579) (lf 78073244631054) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3087335463) (lf 9371765731446508404766) (lf 8707755023276515573828) (lf 3087335463)) (node (lf 1548473) (lf 909801900177178632) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 17247944786) (lf 6376087639) (lf 6376087639)) (node (lf 3506477) (lf 747687700647411732) (lf 3506477) (lf 3506477))) (node (node (lf 33538124849165) (lf 9298275998224501112872) (lf 137447141720146) (lf 33538124849165)) (node (lf 7969930299079227113608) (lf 1062938032275816462) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 8781388844198808289288) (lf 62129453998121) (lf 62129453998121)) (node (lf 7379382255796850196496) (lf 882796790993436694) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 113810124972175) (lf 8855337958876459368472) (lf 137447141425178) (lf 113810124972175)) (node (lf 12550856885) (lf 7896134305132256542774) (lf 12550856885) (lf 12550856885)) (node (lf 5436465225) (lf 90168611192868) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107185) (lf 765688907970199564) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 33537051025429) (lf 9150422815860589019164) (lf 8560181054193896308774) (lf 33537051025429)) (node (lf 4094124061) (lf 8855401038958056620110) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 1071964474259128388) (lf 16711885015) (lf 16711885015)) (node (lf 16980599005) (lf 7231889366900686536718) (lf 16980599005) (lf 16980599005))) (node (node (lf 57727112241189) (lf 9371864810638310735902) (lf 8781695121958818873412) (lf 57727112241189)) (node (lf 117111747322053) (lf 88520081489932) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 1126029660020228204) (lf 17114587343) (lf 17114587343)) (node (lf 3457353) (lf 91267384262676) (lf 3457353) (lf 3457353))) (node (node (lf 130304007577765) (lf 9371783753541599313964) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162635) (lf 10805198868) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835670185) (lf 882780301674709000) (lf 136904835670185) (lf 136904835670185)) (node (lf 8043492064049366286352) (lf 107757643005974) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 82209907429036952849055752) (lf 6862900449926877265948) (lf 765702104525652004) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 8043681238323460374586) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 882796797234806822) (lf 16174948553) (lf 16174948553)) (node (lf 16980287669) (lf 9224281840953506480140) (lf 16980287669) (lf 16980287669))) (node (node (lf 52228882915343) (lf 8855392004271011168284) (lf 1125991174495977510) (lf 52228882915343)) (node (lf 16980091037) (lf 9372081013107238862932) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694811) (lf 108862456643654) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056895) (lf 891790797048430606) (lf 1056895) (lf 1056895))) (node (node (lf 101716168319113) (lf 8855211866882985787432) (lf 108859570667590) (lf 101716168319113)) (node (lf 117661570236615) (lf 76974471659532) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810649) (lf 7231763262812585050120) (lf 1810649) (lf 1810649)) (node (lf 3514795) (lf 108857154650132) (lf 3514795) (lf 3514795))) (node (node (lf 34637770743847) (lf 8855419034664868462636) (lf 34637770743847) (lf 34637770743847)) (node (lf 112713566560397) (lf 141298653020182) (lf 112713566560397) (lf 112713566560397)) (node (lf 68177036410924) (lf 8781695088973470040072) (lf 68177036410924) (lf 68177036410924)) (node (lf 8043618164838932889616) (lf 129749620506646) (lf 8043618164838932889616) (lf 8043618164838932889616)))))) (node (node (node (node (node (lf 40133852274697) (lf 7600977371862391160848) (lf 1071984262045827094) (lf 40133852274697)) (node (lf 34637770711055) (lf 9372080991117006307372) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 5503197206) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 1125974681821560840) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316510998665) (lf 7895918118056491204636) (lf 8707745998485074772004) (lf 97316510998665)) (node (lf 65424633159703) (lf 8043708259921224646714) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107603027) (lf 909818394999078950) (lf 6107603027) (lf 6107603027)) (node (lf 138553767657652) (lf 1125976880844521484) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 86441664369572614550765582) (lf 9298140883638609985564) (lf 8707746001783609655338) (lf 86441664369572614550765582)) (node (lf 4228309039) (lf 9150666042126304673878) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967399051466) (lf 1157562556476244038) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105597) (lf 8781559984283183562766) (lf 2105597) (lf 2105597))) (node (node (lf 8560118009301034123428) (lf 9150368779262130241576) (lf 9224416980828165046342) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 1062938032141598732) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 74768267247624) (lf 2105561) (lf 2105561)) (node (lf 3482023) (lf 111056177938452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 24740957921293) (lf 7526974227183351070744) (lf 882796790993436698) (lf 24740957921293)) (node (lf 105015105872015) (lf 7896134300734210031662) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534031) (lf 107762944606234) (lf 52232104534031) (lf 52232104534031)) (node (lf 69276749652014) (lf 738667307118805004) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 29688827412503) (lf 7379472334386467536924) (lf 90167872995364) (lf 29688827412503)) (node (lf 12416639145) (lf 9371864833728054919240) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 891806195512819754) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 1071934784021889038) (lf 16712016057) (lf 16712016057))) (node (node (lf 29140078370853) (lf 7379481342685233922078) (lf 1125993373518938154) (lf 29140078370853)) (node (lf 516145) (lf 137449759055994) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 1157562556744679498) (lf 8389369885) (lf 8389369885)) (node (lf 3473689) (lf 1745010708) (lf 3473689) (lf 3473689))) (node (node (lf 12483674283) (lf 8855364989270316662824) (lf 1071967769908330570) (lf 12483674283)) (node (lf 110514274869385) (lf 882794047180668942) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 74772293828616) (lf 15369543845) (lf 15369543845)) (node (lf 3473789) (lf 5503139862) (lf 3473789) (lf 3473789)))) (node (node (node (lf 918828892453732493) (lf 6641602569237720039448) (lf 107760058925082) (lf 918828892453732493)) (node (lf 7583703057) (lf 7896026217641687826484) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 141304022384666) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788145326) (lf 8707601870102859120652) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 972878685320454280) (lf 6863008536317934354460) (lf 765703204037279782) (lf 972878685320454280)) (node (lf 11585104751532957843482) (lf 9298122895628379537484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14899929286) (lf 141298653642794) (lf 14899929286) (lf 14899929286)) (node (lf 139654890217658) (lf 7453223274187839537166) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 127005875314855) (lf 7896044219945569435678) (lf 8560199085085080240196) (lf 127005875314855)) (node (lf 1515681) (lf 1044923633363648520) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 1157554862176436328) (lf 8523604055) (lf 8523604055)) (node (lf 3359031) (lf 90165456699412) (lf 3359031) (lf 3359031))) (node (node (lf 90673421238059478307602444) (lf 7822203208151649861676) (lf 1071986461606002796) (lf 90673421238059478307602444)) (node (lf 49483258363979) (lf 1125988427059118094) (lf 49483258363979) (lf 49483258363979)) (node (lf 136905372803303) (lf 747672312853348360) (lf 136905372803303) (lf 136905372803303)) (node (lf 6420169578360718196752) (lf 91267384262678) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 113261375783055) (lf 8855401009271242670104) (lf 137447141720090) (lf 113261375783055)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 1157554857613033508) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464106941382832) (lf 8560172032700990390284) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 85837127663781805736230924) (lf 7822320292945868685340) (lf 9224281855247157641254) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 9150566958536455831630) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 1157562556342026308) (lf 16711885001) (lf 16711885001)) (node (lf 69827243729007) (lf 8707628892800135020558) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57728185999397) (lf 9298086841542593069086) (lf 9224434994127162933316) (lf 57728185999397)) (node (lf 125358554316997) (lf 1157515273583230988) (lf 125358554316997) (lf 125358554316997)) (node (lf 761945) (lf 1157562559160598638) (lf 761945) (lf 761945)) (node (lf 3539277) (lf 93463991631892) (lf 3539277) (lf 3539277))) (node (node (lf 6936768500368374268044) (lf 8043699245025388494892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710733) (lf 141302814277652) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579047833768) (lf 9224263824355973709832) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 6420241635954756255760) (lf 1126007667169984534) (lf 6420241635954756255760) (lf 6420241635954756255760))))) (node (node (node (node (lf 39584029343753) (lf 9150512881256066826256) (lf 130849803452438) (lf 39584029343753)) (node (lf 91277957943850287122137102) (lf 9371765740242601426990) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 141302814277654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 7231763265011608305676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004497941) (lf 9297870667660967264284) (lf 891802891676336164) (lf 29139004497941)) (node (lf 12819292327) (lf 8855392020763685584954) (lf 12819292327) (lf 12819292327)) (node (lf 48933972369477) (lf 91268122820646) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 8781713105571002810380) (lf 8121147447) (lf 8121147447))) (node (node (lf 122058542678175) (lf 9372080982320913285148) (lf 8560181056392919564330) (lf 122058542678175)) (node (lf 12819325111) (lf 9372081014206750490710) (lf 12819325111) (lf 12819325111)) (node (lf 137453719216330) (lf 141300800831562) (lf 137453719216330) (lf 137453719216330)) (node (lf 3449251) (lf 1062927584633438222) (lf 3449251) (lf 3449251))) (node (node (lf 8560118009301034107016) (lf 9371765736944066543656) (lf 9224444002425929318470) (lf 8560118009301034107016)) (node (lf 57729796874311) (lf 88520082243596) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445732885817342951584) (lf 891787497707831304) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391859) (lf 127550328815636) (lf 3391859) (lf 3391859)))) (node (node (node (lf 24191134990349) (lf 6420178589958019465240) (lf 1125991174495322138) (lf 24191134990349)) (node (lf 8781442908838841073806) (lf 9298086850338686091310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 111061479538714) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058063) (lf 1044912086343401484) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253401) (lf 8043555121041219354652) (lf 9224416962136467374116) (lf 1253401)) (node (lf 12416622745) (lf 8855392028460266979400) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470487) (lf 93463991631905) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523849851) (lf 78070828679182) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517413531813) (lf 8855220868584682405918) (lf 8781713122063677227050) (lf 99517413531813)) (node (lf 1056825) (lf 88519813054472) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 141302814277714) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 129749620015124) (lf 3391773) (lf 3391773))) (node (node (lf 59926672416811) (lf 8855401018067335692328) (lf 127551268520018) (lf 59926672416811)) (node (lf 128107132035269) (lf 909815644944941070) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 6272631650169745866760) (lf 16040911047) (lf 16040911047)) (node (lf 3383707) (lf 90165456699414) (lf 3383707) (lf 3383707)))) (node (node (node (lf 43433863553039) (lf 7379517368183718068248) (lf 111056177938458) (lf 43433863553039)) (node (lf 16174686383) (lf 9372080995515052818484) (lf 16174686383) (lf 16174686383)) (node (lf 131405532684431) (lf 882795697723179044) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 7231871351402665394188) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50031738740763) (lf 9371765730346996776988) (lf 882796791933206566) (lf 50031738740763)) (node (lf 12819325099) (lf 9150666036628746534988) (lf 12819325099) (lf 12819325099)) (node (lf 8120901717) (lf 1157536168062566468) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 8781388847497343172622) (lf 2072701) (lf 2072701))) (node (node (lf 126455515512999) (lf 9297996769550045495326) (lf 9224281871739832057924) (lf 126455515512999)) (node (lf 2105505) (lf 1071945231127920648) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 141302814392424) (lf 14967070935) (lf 14967070935)) (node (lf 3375425) (lf 90167872618516) (lf 3375425) (lf 3375425))) (node (node (lf 103915460059301) (lf 7822230229749414133804) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 91270269943828) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608430249) (lf 8560054936911655288840) (lf 128108608430249) (lf 128108608430249)) (node (lf 8043483056850111528976) (lf 909820588183601174) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 9346855575561) (lf 9372026936926361485336) (lf 747687706016137252) (lf 9346855575561)) (node (lf 11363464596172608667668) (lf 8855419040162426601526) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448525) (lf 90170758971428) (lf 14027448525) (lf 14027448525)) (node (lf 1007699) (lf 891789697536802828) (lf 1007699) (lf 1007699))) (node (node (lf 990895282853224588) (lf 9298059818845317169180) (lf 91267384623142) (lf 990895282853224588)) (node (lf 12685107373) (lf 9298239990318203011150) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 141300532396102) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578824415) (lf 7453367389375915655182) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 97318121824421) (lf 8855401012569777553438) (lf 909835981883523142) (lf 97318121824421)) (node (lf 47284235075655) (lf 882794047046451212) (lf 47284235075655) (lf 47284235075655)) (node (lf 1056849) (lf 630578716099051528) (lf 1056849) (lf 1056849)) (node (lf 3539285) (lf 93466407550996) (lf 3539285) (lf 3539285))) (node (node (lf 8707709974640019669132) (lf 7896134299634698403884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 7919116308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 909801899438981128) (lf 68727060930605) (lf 68727060930605)) (node (lf 9371720687753653223440) (lf 108859570569238) (lf 9371720687753653223440) (lf 9371720687753653223440))))) (node (node (node (node (lf 110512261177481) (lf 9372026932528314974224) (lf 882795691481792538) (lf 110512261177481)) (node (lf 97318524477583) (lf 7600959373956556062766) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 10805493782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399170220) (lf 8781289767206029213708) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 28589181566997) (lf 7600815248872875294748) (lf 9224263839749136498724) (lf 28589181566997)) (node (lf 3825655833) (lf 8855419042361449857082) (lf 3825655833) (lf 3825655833)) (node (lf 46734814781461) (lf 1157554857747251238) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 9224443970540092112908) (lf 7986667575) (lf 7986667575))) (node (node (lf 270365) (lf 8043537107742221467678) (lf 909820588720734250) (lf 270365)) (node (lf 12819292335) (lf 9372081028500401651824) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 1157554860163170378) (lf 6241869901) (lf 6241869901)) (node (lf 3408145) (lf 8781695092272004923406) (lf 3408145) (lf 3408145))) (node (node (lf 31888924573739) (lf 7896107275837910876200) (lf 1071967769371230282) (lf 31888924573739)) (node (lf 48933166948361) (lf 88520215674894) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908965) (lf 74774709698568) (lf 1908965) (lf 1908965)) (node (lf 3449251) (lf 137447141425172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95118293082253) (lf 7822131139562495524888) (lf 1062942977795899418) (lf 95118293082253)) (node (lf 1450033) (lf 9150548926545760272430) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 127554154201114) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 765688905285713932) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84628054252200188107210772) (lf 6862972507520915324956) (lf 9224443983734231646244) (lf 84628054252200188107210772)) (node (lf 16711622809) (lf 9298239987019668127816) (lf 16711622809) (lf 16711622809)) (node (lf 52232641372183) (lf 1044928582843695146) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727731871803) (lf 78070828711950) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125356406571173) (lf 8043600158137004769310) (lf 7453376426261984362564) (lf 125356406571173)) (node (lf 1564849) (lf 882794046778015752) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 130850541650002) (lf 16980353229) (lf 16980353229)) (node (lf 3424553) (lf 127550328356884) (lf 3424553) (lf 3424553))) (node (node (lf 59927477723179) (lf 9371927866530652176424) (lf 1126029657402867794) (lf 59927477723179)) (node (lf 128106595131529) (lf 141296774299662) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 738665111182671880) (lf 1908841) (lf 1908841)) (node (lf 3539327) (lf 90167872618518) (lf 3539327) (lf 3539327)))) (node (node (node (lf 42884040622095) (lf 9371765728147973521432) (lf 129749620506650) (lf 42884040622095)) (node (lf 11879653521) (lf 7896107283534492270646) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297806) (lf 1157536165915082788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279994892218925104) (lf 747674511876603916) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 49481915809819) (lf 7822257242551085383708) (lf 882796794349125670) (lf 49481915809819)) (node (lf 1126004373065261226) (lf 9372062994310682837068) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901657) (lf 1157552660737228868) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 747675608972312590) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 26940786663461) (lf 8043681222930297585694) (lf 107760059039812) (lf 26940786663461)) (node (lf 5100863557) (lf 88520081440780) (lf 5100863557) (lf 5100863557)) (node (lf 14967038159) (lf 1157555961956515948) (lf 14967038159) (lf 14967038159)) (node (lf 3506497) (lf 1044926379994693652) (lf 3506497) (lf 3506497))) (node (node (lf 130304812884139) (lf 7527109346167288709164) (lf 130304812884139) (lf 130304812884139)) (node (lf 14631420107) (lf 108862456250388) (lf 14631420107) (lf 14631420107)) (node (lf 136905372803273) (lf 882780299258789896) (lf 136905372803273) (lf 136905372803273)) (node (lf 7379409277394614468624) (lf 93466407550998) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 82208726765350394861289480) (lf 6420178592157042720796) (lf 8560054952304818077732) (lf 82208726765350394861289480)) (node (lf 1482917) (lf 9372062982216054931510) (lf 1482917) (lf 1482917)) (node (lf 14027432137) (lf 1157562554194542628) (lf 14027432137) (lf 14027432137)) (node (lf 16711852213) (lf 909804096046317580) (lf 16711852213) (lf 16711852213))) (node (node (lf 34636696870935) (lf 9371864809538799108124) (lf 9224434977634488516646) (lf 34636696870935)) (node (lf 16980091061) (lf 8855419056655101018196) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 1157554859894734918) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099197104318) (lf 882783600209592334) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 97318121824393) (lf 9298140884738121613342) (lf 1044943972181098566) (lf 97318121824393)) (node (lf 118211393167559) (lf 1157536164304470028) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 630578722541502472) (lf 1827025) (lf 1827025)) (node (lf 3440993) (lf 1044942872669356052) (lf 3440993) (lf 3440993))) (node (node (lf 26941189316623) (lf 9371873825534146887724) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 10804740118) (lf 114912724082829) (lf 114912724082829)) (node (lf 68177238007852) (lf 1071931485487513608) (lf 68177238007852) (lf 68177238007852)) (node (lf 7895990169053459496976) (lf 1071967769371164694) (lf 7895990169053459496976) (lf 7895990169053459496976))))) (node (node (node (node (lf 109962438246537) (lf 5829873772398985314328) (lf 1062939679260966938) (lf 109962438246537)) (node (lf 131403384971431) (lf 9371846805035894243374) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232104534087) (lf 141298250317850) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574767) (lf 738667307118788620) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 9297915703657241051164) (lf 9224281854147646013476) (lf 30238650343447)) (node (lf 3825541145) (lf 9298239979323086733370) (lf 3825541145) (lf 3825541145)) (node (lf 12544200349672429617172) (lf 141298385207334) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 13872528070710259417144) (lf 738668406630416398) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1319069) (lf 7895981169550786134046) (lf 1044928579018309674) (lf 1319069)) (node (lf 17114325167) (lf 10805583892) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 111061479899210) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 9224434964440348983310) (lf 3522833) (lf 3522833))) (node (node (lf 102816082665643) (lf 8855355982071061905448) (lf 8781695125257353756746) (lf 102816082665643)) (node (lf 99135754527527676485861384) (lf 747686058359308302) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 74772293795848) (lf 15906676933) (lf 15906676933)) (node (lf 3375485) (lf 130849803452436) (lf 3375485) (lf 3375485)))) (node (node (node (lf 94568470151309) (lf 9371657641756916432920) (lf 107757643005978) (lf 94568470151309)) (node (lf 3288702993) (lf 9150666020136072118318) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 141303216979994) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773255855) (lf 6272631652368769122316) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 101165808427144) (lf 8043564128240474112028) (lf 765703201621360678) (lf 101165808427144)) (node (lf 67624193450011) (lf 9372081006510169096264) (lf 67624193450011) (lf 67624193450011)) (node (lf 122060287959238) (lf 1071950180607967274) (lf 122060287959238) (lf 122060287959238)) (node (lf 8255135803) (lf 1125977980355690510) (lf 8255135803) (lf 8255135803))) (node (node (lf 3624206375) (lf 7379535385880762466334) (lf 8781541999571487998020) (lf 3624206375)) (node (lf 1548465) (lf 1157536164036034568) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 137447141425185) (lf 6376087631) (lf 6376087631)) (node (lf 3522861) (lf 765702099425329172) (lf 3522861) (lf 3522861))) (node (node (lf 59927477723173) (lf 9372062974519473537064) (lf 1062977063327989864) (lf 59927477723173)) (node (lf 8560262142083443769480) (lf 1071945231530573838) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 738665113598590984) (lf 66527500509225) (lf 66527500509225)) (node (lf 7600743184681767469072) (lf 891803990382395414) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 113811198713999) (lf 9298059816646293913624) (lf 1062977062656868378) (lf 113811198713999)) (node (lf 1499317) (lf 9150512902146787754038) (lf 1499317) (lf 1499317)) (node (lf 7583965263) (lf 141298250694692) (lf 7583965263) (lf 7583965263)) (node (lf 132507057856689) (lf 8781415867995595816972) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 51129237069845) (lf 9297996768450533867548) (lf 891803993603883046) (lf 51129237069845)) (node (lf 8389107771) (lf 9150548944137946316878) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 1157555959272161348) (lf 14564384921) (lf 14564384921)) (node (lf 16980598973) (lf 7305676343195658960910) (lf 16980598973) (lf 16980598973))) (node (node (lf 57727649128487) (lf 7896134291938117009438) (lf 1044942873609175108) (lf 57727649128487)) (node (lf 125907840344261) (lf 141296639623180) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966972575) (lf 1157562559026380908) (lf 14966972575) (lf 14966972575)) (node (lf 3490121) (lf 1125991174495322132) (lf 3490121) (lf 3490121))) (node (node (lf 130304007577741) (lf 7527172396562072010796) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458688581) (lf 17247649812) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052579048063176) (lf 7453376393276635529224) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 7379454313390888255504) (lf 1044942872669356054) (lf 7379454313390888255504) (lf 7379454313390888255504)))) (node (node (node (lf 79724190736521) (lf 7379409283991684235292) (lf 7305793448880598712356) (lf 79724190736521)) (node (lf 31339772698647) (lf 9298059835337991585850) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 1157532867514368038) (lf 14027399313) (lf 14027399313)) (node (lf 138555109966036) (lf 1044912086343893004) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 52231030431771) (lf 8043744272225569259548) (lf 7305793452179133595690) (lf 52231030431771)) (node (lf 4228341815) (lf 8855419057754612645974) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 141300532691014) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056893) (lf 8560181040999756775438) (lf 1056893) (lf 1056893))) (node (node (lf 128105521160357) (lf 7379481348182792060968) (lf 1126008766681727046) (lf 128105521160357)) (node (lf 126457663258823) (lf 141296640081932) (lf 126457663258823) (lf 126457663258823)) (node (lf 1810641) (lf 7305550239107557474312) (lf 1810641) (lf 1810641)) (node (lf 3539297) (lf 1044943972181000212) (lf 3539297) (lf 3539297))) (node (node (lf 25841409253391) (lf 9371927868729675431980) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 107762944606230) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091621) (lf 1044909888260341768) (lf 139104396091621) (lf 139104396091621)) (node (lf 7527172381168909221904) (lf 130849266352150) (lf 7527172381168909221904) (lf 7527172381168909221904)))))) (node (node (node (node (node (lf 40134926016521) (lf 9298077826646756917264) (lf 127551268519958) (lf 40134926016521)) (node (lf 61027123585063) (lf 7600878309163263246382) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886822541) (lf 10805198870) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 639588114242846732) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674638256168252850316) (lf 8043492070646436053020) (lf 8781532974780047196196) (lf 7674638256168252850316)) (node (lf 11437512784544570728486) (lf 9298086856935755857978) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 6107619411) (lf 1157536166049300518) (lf 6107619411) (lf 6107619411)) (node (lf 1135043460841767092) (lf 8707908114877520871436) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 122608365592719) (lf 9371927859933582409756) (lf 8781532978078582079530) (lf 122608365592719)) (node (lf 4228309023) (lf 9298239994716249522262) (lf 4228309023) (lf 4228309023)) (node (lf 122060556427466) (lf 111056177938465) (lf 122060556427466) (lf 122060556427466)) (node (lf 2105593) (lf 909805197973864462) (lf 2105593) (lf 2105593))) (node (node (lf 8560081976655523119240) (lf 9371729708147047514152) (lf 1062958371630317638) (lf 8560081976655523119240)) (node (lf 48933166964805) (lf 1157554856002420748) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 738665108095533064) (lf 1777825) (lf 1777825)) (node (lf 3506545) (lf 1044946171204288532) (lf 3506545) (lf 3506545)))) (node (node (node (lf 42333143965709) (lf 8043483061248158040088) (lf 909818389160312858) (lf 42333143965709)) (node (lf 131403384938639) (lf 8043708253324154880046) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 141300398063642) (lf 61028197556239) (lf 61028197556239)) (node (lf 61580100878382) (lf 765688905285681164) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 47281013456919) (lf 7527046286976412385308) (lf 1125990074984054820) (lf 47281013456919)) (node (lf 12416639129) (lf 8855365006862502707272) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 1157533967294447658) (lf 48934106587159) (lf 48934106587159)) (node (lf 16711884985) (lf 78073244581902) (lf 16711884985) (lf 16711884985))) (node (node (lf 2953117733) (lf 7600842271570151194654) (lf 8707908131370195288106) (lf 2953117733)) (node (lf 499769) (lf 725156514947497992) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 127550328815649) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 111055640641556) (lf 3490073) (lf 3490073))) (node (node (lf 1417261) (lf 9150512894450206359592) (lf 1126010965705277514) (lf 1417261)) (node (lf 114912455614601) (lf 882783600947789838) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1044909887320178696) (lf 16040927463) (lf 16040927463)) (node (lf 3506557) (lf 7919058966) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1171471) (lf 7822194189957278826520) (lf 1126007667169984538) (lf 1171471)) (node (lf 11879702701) (lf 8043618184630142189620) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717199) (lf 747687708901818404) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712428351662) (lf 8781388846397831544844) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 32437673631771) (lf 7527091322972686172188) (lf 9224137740059081523238) (lf 32437673631771)) (node (lf 12685107371) (lf 9371909871923351961676) (lf 12685107371) (lf 12685107371)) (node (lf 1777753) (lf 1157562554597195818) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 738668409717555214) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 127005875364007) (lf 8043618172535514284062) (lf 8707773037675025088580) (lf 127005875364007)) (node (lf 2105529) (lf 1157552656710696968) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 1071984265468428392) (lf 8523604047) (lf 8523604047)) (node (lf 3506487) (lf 1044925280483049492) (lf 3506487) (lf 3506487))) (node (node (lf 97318390292645) (lf 8855220876281263800364) (lf 1126029657402949740) (lf 97318390292645)) (node (lf 5235114059) (lf 1157562552718147598) (lf 5235114059) (lf 5235114059)) (node (lf 132506789404873) (lf 7231889363602151653384) (lf 132506789404873) (lf 132506789404873)) (node (lf 6862891436130552741904) (lf 1125991174495322134) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 927837191354318991) (lf 9371909843336049639448) (lf 7231871364596804927524) (lf 927837191354318991)) (node (lf 31339638464533) (lf 9150548930943806783542) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965257) (lf 1071946882073083940) (lf 7583965257) (lf 7583965257)) (node (lf 9445818463007429755056) (lf 8781532961585907662860) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 103364831715468) (lf 7896107269240841109532) (lf 1044926379995054118) (lf 103364831715468)) (node (lf 8389107757) (lf 9298140911126400680014) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 909835987185123398) (lf 14564270233) (lf 14564270233)) (node (lf 69826975227999) (lf 8781415869095107444750) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 57727112224777) (lf 8043735266125826129950) (lf 1071964471373447236) (lf 57727112224777)) (node (lf 1630279) (lf 747686058225090572) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 137449758998646) (lf 761937) (lf 761937)) (node (lf 3359055) (lf 1044928579017981972) (lf 3359055) (lf 3359055))) (node (node (lf 8707709976289488486564) (lf 8855355984270085161004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 129753177489428) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 909801897023062024) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 7379472327789397770256) (lf 909835981346619414) (lf 7379472327789397770256) (lf 7379472327789397770256))))) (node (node (node (node (lf 39585103085577) (lf 9298086833846011674640) (lf 1126030756914511894) (lf 39585103085577)) (node (lf 97318524510375) (lf 8043618181331607306286) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 141303082745878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135039063399366860) (lf 639588118403596300) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 46731190542357) (lf 9371657643955939688476) (lf 8560181053094384680996) (lf 46731190542357)) (node (lf 104465954168998) (lf 8043744288718243676218) (lf 104465954168998) (lf 104465954168998)) (node (lf 48933972369429) (lf 141298384912422) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827109511255) (lf 1062926485793112076) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 999903581619609742) (lf 6715371534432717832222) (lf 8707755008982864412714) (lf 999903581619609742)) (node (lf 12819325103) (lf 9372063002007264231514) (lf 12819325103) (lf 12819325103)) (node (lf 137453853434058) (lf 1044946175029739594) (lf 137453853434058) (lf 137453853434058)) (node (lf 3482023) (lf 1071934784022396942) (lf 3482023) (lf 3482023))) (node (node (lf 1400875) (lf 8043618178033072422952) (lf 1126008766682021958) (lf 1400875)) (node (lf 57730333745223) (lf 1125988426924900364) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 909801896485748744) (lf 1892581) (lf 1892581)) (node (lf 3539315) (lf 129749620506644) (lf 3539315) (lf 3539315)))) (node (node (node (lf 41783321034765) (lf 6862900447727854010392) (lf 882798990016725018) (lf 41783321034765)) (node (lf 8781505959783715651726) (lf 9371873826633658515502) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61029271330831) (lf 141300800765978) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192058031) (lf 1062926485121318924) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13745439023113) (lf 8855211860285916020764) (lf 8781713118765142343716) (lf 13745439023113)) (node (lf 16711622837) (lf 9298113886230101524552) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 93469293559850) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979483) (lf 1071934784021905422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125905692598437) (lf 6862999530218191224862) (lf 1062942978467528746) (lf 125905692598437)) (node (lf 96718788214909369626001440) (lf 738678858701897736) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 129753177489490) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 7919026196) (lf 3490077) (lf 3490077))) (node (node (lf 33538124898341) (lf 9150548923247225389096) (lf 1126027458379579474) (lf 33538124898341)) (node (lf 114912455598217) (lf 78070828769294) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 7231862342004387381256) (lf 16040911015) (lf 16040911015)) (node (lf 3408255) (lf 1044925280483049494) (lf 3408255) (lf 3408255)))) (node (node (node (lf 43433863667727) (lf 7896026202248525037592) (lf 1062960569982205978) (lf 43433863667727)) (node (lf 11879686313) (lf 7896044233139708969014) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297862) (lf 1157532867380150308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184944) (lf 7305658327697637818380) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 31887850700827) (lf 7379535384781250838556) (lf 8560172046994641551398) (lf 31887850700827)) (node (lf 16845889723) (lf 9298239989218691383372) (lf 16845889723) (lf 16845889723)) (node (lf 5973385241) (lf 107762944720964) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227553884) (lf 738668412133474318) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 126456052383911) (lf 9371783745845017919518) (lf 1044942872669470788) (lf 126456052383911)) (node (lf 9445588753034933305504) (lf 88519813808136) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 1126027460996972648) (lf 14967070927) (lf 14967070927)) (node (lf 3408193) (lf 1125990074983677972) (lf 3408193) (lf 3408193))) (node (node (lf 95119232770189) (lf 7896026213243641315372) (lf 95119232770189) (lf 95119232770189)) (node (lf 119860593524939) (lf 93461307203604) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789388489) (lf 765686711362863112) (lf 132506789388489) (lf 132506789388489)) (node (lf 9371648630159615164432) (lf 93463991631894) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 26939175854089) (lf 9372080980121890029592) (lf 7231889378995314442276) (lf 26939175854089)) (node (lf 12416622757) (lf 9150566945342316298294) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 90168611487780) (lf 14027448521) (lf 14027448521)) (node (lf 203417839386706) (lf 8560181039900245147660) (lf 203417839386706) (lf 203417839386706))) (node (node (lf 990895282853224588) (lf 9371846795140289593372) (lf 1125991174495682598) (lf 990895282853224588)) (node (lf 12685107357) (lf 9298276019115222040654) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 1044943976006484038) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204578824383) (lf 882783597793673230) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101716168335525) (lf 9371909846634584522782) (lf 8560199086184591867974) (lf 101716168335525)) (node (lf 5235081287) (lf 1157532865769537548) (lf 5235081287) (lf 5235081287)) (node (lf 106390194915959185433296928) (lf 630578720125583368) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359067) (lf 891820483057057812) (lf 3359067) (lf 3359067))) (node (node (lf 8707709976289488437388) (lf 8043708252224643252268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 10805493780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 9224281838754483224584) (lf 62129722466349) (lf 62129722466349)) (node (lf 7379481334988652527632) (lf 1126008766681628694) (lf 7379481334988652527632) (lf 7379481334988652527632))))) (node (node (node (node (lf 110512261243017) (lf 9298275985030361579536) (lf 909817289648668698) (lf 110512261243017)) (node (lf 131403519221903) (lf 7896107279136445759534) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 17247944726) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 639588120819515404) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46181367611413) (lf 7822176177757792567324) (lf 909817290185850916) (lf 46181367611413)) (node (lf 3825639465) (lf 9150566947541339553850) (lf 3825639465) (lf 3825639465)) (node (lf 48933972254741) (lf 1071947981584711718) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 1125976880844816396) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270361) (lf 6862963501421172195358) (lf 8707773023381373927466) (lf 270361)) (node (lf 12819292319) (lf 9372081032898448162936) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 1071967772794011722) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 1044913186795225102) (lf 3440913) (lf 3440913))) (node (node (lf 3087368235) (lf 8855337967672552390696) (lf 111058593923146) (lf 3087368235)) (node (lf 57729259970569) (lf 88520215707662) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 738665108095549448) (lf 15638241477) (lf 15638241477)) (node (lf 3473785) (lf 1062977062656868372) (lf 3473785) (lf 3473785)))) (node (node (node (lf 112710479126669) (lf 7895918115857467949080) (lf 93466407551002) (lf 112710479126669)) (node (lf 3288719405) (lf 9371909855430677545006) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 141302814277658) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 76971317084172) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84628054252200188107210760) (lf 7379481341585722294300) (lf 1125990074984349732) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 9372026963314640552008) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 1157552658992398378) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523833435) (lf 1044913185855062030) (lf 8523833435) (lf 8523833435))) (node (node (lf 1368103) (lf 8855256897381701435422) (lf 891820483862380612) (lf 1368103)) (node (lf 1564833) (lf 891801246032773128) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 141303216980050) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 129749620047892) (lf 3457321) (lf 3457321))) (node (node (lf 59926403964941) (lf 9298239969427482083368) (lf 130849803452498) (lf 59926403964941)) (node (lf 128107668906121) (lf 1044923633766301710) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 8560027915313891016712) (lf 66528037642313) (lf 66528037642313)) (node (lf 5829855753602429288464) (lf 1125990074983677974) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 42884040736783) (lf 8043618169236979400728) (lf 130849266352154) (lf 42884040736783)) (node (lf 16174686377) (lf 9371846809433940754486) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 90165456699425) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107241) (lf 9224119711366920847372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 8043618171436002656284) (lf 9224254833649393369126) (lf 1286173)) (node (lf 4094124085) (lf 9372081008709192351820) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 1062957275004371012) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025498287898684) (lf 747675611388231694) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 31338833174565) (lf 7600977379558972555294) (lf 1126007667170099268) (lf 31338833174565)) (node (lf 5637734469) (lf 88520081457164) (lf 5637734469) (lf 5637734469)) (node (lf 17114587351) (lf 129753177571436) (lf 17114587351) (lf 17114587351)) (node (lf 3522881) (lf 1062940778772611092) (lf 3522881) (lf 3522881))) (node (node (lf 130303739125901) (lf 8043618180232095678508) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 141300532297748) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 8560172030501967134728) (lf 136905372803241) (lf 136905372803241)) (node (lf 7526983229984559317008) (lf 891820483057057814) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 82209907429036952849072140) (lf 6641539521041959993372) (lf 8707628904894762926116) (lf 82209907429036952849072140)) (node (lf 12416622757) (lf 9372080996614564446262) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 765703206922960934) (lf 16174948557) (lf 16174948557)) (node (lf 16980418773) (lf 8781559983183671934988) (lf 16980418773) (lf 16980418773))) (node (node (lf 52228882915351) (lf 8043708243428550230044) (lf 1071947978699030566) (lf 52228882915351)) (node (lf 12684992669) (lf 9298239993616737894484) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694859) (lf 1071965573770756166) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153061708313116862) (lf 9224254820455253835790) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 101716168335497) (lf 9371927861033094037534) (lf 1062958370959016006) (lf 101716168335497)) (node (lf 127007486189767) (lf 76971317141516) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105567) (lf 6051171642093026263048) (lf 2105567) (lf 2105567)) (node (lf 3473761) (lf 107760058925076) (lf 3473761) (lf 3473761))) (node (node (lf 61026184060967) (lf 8855392013067104190508) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793849541) (lf 141298250317846) (lf 121509793849541) (lf 121509793849541)) (node (lf 61579966644268) (lf 74774710206472) (lf 61579966644268) (lf 61579966644268)) (node (lf 8855220860888101011472) (lf 111058593857558) (lf 8855220860888101011472) (lf 8855220860888101011472))))) (node (node (node (node (lf 109962438312073) (lf 6346382606463792283672) (lf 90167872618522) (lf 109962438312073)) (node (lf 105015105904783) (lf 7600977388355065577518) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197556295) (lf 141298384551962) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 1044912086343385100) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 9371702679952213475356) (lf 1044925280483426340) (lf 47830836387863)) (node (lf 8120639529) (lf 9372062984415078187066) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 1157562554328760358) (lf 14564368581) (lf 14564368581)) (node (lf 13872528070710259286072) (lf 747675606019375118) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1319065) (lf 8043555122140730982430) (lf 1062942977796227114) (lf 1319065)) (node (lf 17114325151) (lf 93469293944874) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 111059332415562) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 1071934784559497230) (lf 3375385) (lf 3375385))) (node (node (lf 102266259734699) (lf 9298077839840896450600) (lf 1044946172144058442) (lf 102266259734699)) (node (lf 114912455614661) (lf 1157516373229092878) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 1062924286098063368) (lf 15906676901) (lf 15906676901)) (node (lf 3391869) (lf 1126030756914511892) (lf 3391869) (lf 3391869)))) (node (node (node (lf 112160656195725) (lf 6715371531134182948888) (lf 1044942872669356058) (lf 112160656195725)) (node (lf 7583703085) (lf 9298239972726016966702) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717255) (lf 10805493786) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144046262788341966) (lf 7231862344203410636812) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 118757994471560) (lf 8855220867485170778140) (lf 8560054953404329705510) (lf 118757994471560)) (node (lf 67623924883483) (lf 8855365009061525962828) (lf 67623924883483) (lf 67623924883483)) (node (lf 14899937495) (lf 1157555957527330858) (lf 14899937495) (lf 14899937495)) (node (lf 139105067032763) (lf 6272631653468280750094) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3624255527) (lf 7527109338470707314718) (lf 891820486278299716) (lf 3624255527)) (node (lf 1548449) (lf 74772293885960) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 137449758998610) (lf 8523604059) (lf 8523604059)) (node (lf 3359023) (lf 882795691481792532) (lf 3359023) (lf 3359023))) (node (node (lf 59926403915789) (lf 9372080988917983051816) (lf 9224435013918372233320) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 1157555955648282638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 65978214719528) (lf 7231871349203642138632) (lf 65978214719528) (lf 65978214719528)) (node (lf 7895891089861657165840) (lf 91264968343574) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 113811198828687) (lf 9371864807339775852568) (lf 127551268519962) (lf 113811198828687)) (node (lf 1532085) (lf 9371873831031705026614) (lf 1532085) (lf 1532085)) (node (lf 5436465169) (lf 1044925284308811812) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107210014928) (lf 765688910386118668) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 33537051025421) (lf 9371783744745506291740) (lf 909818389697478694) (lf 33537051025421)) (node (lf 4094074925) (lf 9298122896727891165262) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 107762945015876) (lf 14564368585) (lf 14564368585)) (node (lf 139105067180253) (lf 7453250295785603809294) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 57728185999399) (lf 8043708244528061857822) (lf 9224416979728653418564) (lf 57728185999399)) (node (lf 116561924391109) (lf 738667307118895116) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587295) (lf 130852689199214) (lf 17114587295) (lf 17114587295)) (node (lf 3391821) (lf 882798990016725012) (lf 3391821) (lf 3391821))) (node (node (lf 103915460010125) (lf 8855337969871575646252) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 127550328414228) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063144) (lf 891787498513547272) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 7600815242275805528080) (lf 1062957271447273494) (lf 7600815242275805528080) (lf 7600815242275805528080)))) (node (node (node (lf 97316511015053) (lf 7526983236581629083676) (lf 7453367401470543560740) (lf 97316511015053)) (node (lf 65424767508503) (lf 8043699252721969889338) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948497) (lf 891803990382395425) (lf 16174948497) (lf 16174948497)) (node (lf 138555109966004) (lf 1062926485121810444) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 34636696838159) (lf 9371909845535072895004) (lf 7453367404769078444074) (lf 34636696838159)) (node (lf 4228341807) (lf 9150566962934502342742) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 1126008766681628705) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056889) (lf 891790799464349710) (lf 1056889) (lf 1056889))) (node (node (lf 128104447385737) (lf 7600842277067709333544) (lf 8707908146763358076998) (lf 128104447385737)) (node (lf 126458200129735) (lf 1044923633632083980) (lf 126458200129735) (lf 126458200129735)) (node (lf 2105565) (lf 639585919380340744) (lf 2105565) (lf 2105565)) (node (lf 3408241) (lf 1062958370958917652) (lf 3408241) (lf 3408241))) (node (node (lf 61026049810471) (lf 9150666019036560490540) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 108862456250390) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 1062924286769856520) (lf 132507057823917) (lf 132507057823917)) (node (lf 7600959357463881646096) (lf 7919517718) (lf 7600959357463881646096) (lf 7600959357463881646096)))))))
set_option maxRecDepth 524288 in
private def p34429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c3a98777016e4aa4382870314ee1be42bb834d06721494174856f065e040c086893a88bb16142bf92bf08ba4b0425152bf8e061c1c53a8585069a0d1c150864f0f03031442a445d8e0e1c1422e8b470993165433e445d8e061c1c53a8a61099a1c1453b86f90d421e5c38787370f261c3438b870914e611742f58a590bda274495885890afe0d2c1a08243099210540f7835d024605ac343812d1319132601180390ff2046495f445d8e061c1c53a92b11696193c6a283ab19ea0e0c22e84c906e1193e14f82a1131a005c42a445da5622d2c6a283ab076a1c0c3848a73048611743c0870d0f261c1c53a86f90d41117695887030e1229cc37c85890afe15dc32a864f08c61174235861914b2297c3fc841500fa115a121c243048a263400a87f8a5834ac4381870914e61c1453b835b14b217ac5a583b51a894afe235807aa563166c381870714ea1c2438285850afe183c95884cd09a2298452b835b09454af627e8d0ca57709142358654a5631c24382860f0c221c0c2bf834d06824ac492dd25b11994ac695885e90e061c1c53a870914e61c1453b86f90b0a0d341a3852505d21b5c95c879f06560a7c150870b131a21543bf80c50caa005c2338a56a5730ba429286a10dae1e4495bc7a10f3d4ad62c4834d069600e404552b384ca19fa958c7030e0e29d43848a730e0a16242c285b50b7216dc4c68a570b361844307867d255a0d6c1dc52af8ca2011c30c822e8e531c4c39452ad8e0e1c141a583470b2219fc2d8812d03094aae52f854912754aa607588cca54f0d4425152a586b619f2951ccbb170e06c463252a18afe0d341a080eea53f32ec6aa81ff19294a76682841f1ac94a6e2d18a3ea53334c494bc66b1ab14a5638287030d894a4e2d68380a52319b469b528f8b361c24382860ea51b1c0c2ad858ca4cf093c0969266a517093c096818291634a2c16e82d911614a2e45182e711b94a2692f8750a4eb11d493a5287867215dc08746078c0e164292cc56f24b21272942c56f0dd21eac3b8528382820a3a940c2ef24ff0474075527d823a0bbc186834ea4f716940995279809a012c4165277848e07aa93ac35b077549ce0fe813a92a311bc2a7926912a216341e6927189be0d92333c70908f6199a5b7cb6d16de0d3a937c5770af20d3a936c35b0a5e10322e6c5cd0ba61642935c7090ccd49a6293852906c920ce419804910911d3e3a7832ea4c7192c313495188de498c2c6492592a20134025892492a325440248a14a4cf060c0c685ab02a1495692a832ea4cb04b40c6410b8236042a931c3a108a14986389877ca4bf1c343c947398f421ce292ec11d0a6e496e01d80eca4b31dcc92bc7a10ed51de638887790add071629085f1038a0fbc39d87638ef61d8a92ac74d0f571eb43d55253879a141a928d0a709f24272927c4e50d51313e6278c4d069d49362cb8362a49708640d25249859e0a3413152478b621642922c5a50269490e5b28b61069d31d612782f3025a0792639cc7318ea0d3a061c11f018616141a747438f2a1d0a920c5ab0b2148fe2c98590817b047c05e41098236042291ec4df08ea0d6c1df523b88ea102a415c11b023e20aa63bcc7718f20d3a91cc5b102a148de13a8262a46b0f5c1e4523386ba1642918c5af0b21030e08f80c2a45f16c41c0522d82360c44084522b8b5a1642914c1f12445489e2d28590a44b12b4253856e8e931eb43a4522385a60692910c5ad2261487e3d0872ca43b1c04329921b865e1e0c3c28752a433078c09a52178dfa1c042fa5215839e00f2909c5a30b211d9e3d68766974707fc1048ba2a41f15fc2bb850892f704dc38487050e0615fc2bb834b067225ec36186c505a6483c31f86410452111c283521183fa066a907c58f0e0a1c0c8f486c4a40303c406a49c98e121c1c4e451e18962305a8e7c38306dd27262dd85bd160925ee38287030d861c1438192010d8a0adc169897b197e166c6aa85a323c125ee4bd859b196604dc8e78339069608ac38483471a6216542d18d2d030a3174325815b130525ee2bf85770a0e16542cd85a30cd60d041a581e7026e0ce41158d590e121c0c4bd8c61196e06cc0ff89cb1392271c30d89c1079a270a4bdc347069604dc0c2864b12f6056c638497b8e121c143818983136e26e44bd86210be226941e6899ca40348042c8520d8b421642900c7050e061b1415b82d3240234dc8e98cb2a4130fec1b252018e0a1c0c36282d3056e163c2bf85770a0e1c1c2c2867d147e128c1a8920124120b4c905c66b1989482615b91d2a40332fc8f09200a40b1c243829204a40f0364069520583a21842901c1ff032d480638487051aaa33748ffc3f90c1d47f6104813ea3f7358420f8cfca3f30e241b7409b81b2026a8fbc58f0e121c1c2c485850b520eec2f351f580fa01928f9c69714852bc63498af0947f1c1c38282750cfd27263848705147e27228f8c07d077947be20f83ca947f1c2438285ef0be228fa8f6c57f0aee141a4e4c9c90bd6271a8f5c285027947a6383870523cf097c33f51e5837e0f948f1c0d9006547868e98199036631a28efc3df06b1477612d867ea3b730f468c84f91a6d47660db83e513c9475e20f8372a3ab1c24381821d0c81474e0ff819aa3a3129424451cf9a6e07fc64751cd86960d1c0a08184a39716242c283750771) (ReplayFast.packedGroup 6 0x2b1e39187950e2d2a962d0840a94eb080c64c47458f5a1d12539c5e90dad29863bd87268f0716ec3c14a5f99e2344420f8d48919b0ba407247f98e121c0c3fc85b711991fe638487030ff22ada52cc34b068e4992343c5b90d0d295e384870513a3166c30849a18ade01dc3878776933715bc4c6c7230f2a1dd2387c70f0e311cc63d6873092b705c42f348f586960d0401f81ee8e2733d469884af1ab10e7638487050e060e743898b14919b16f44dc485f9ab2202667083df1a411fe62dc899a8f07001c5a347818d262c223b5c7070e0a1c0c58b869316191d7e2b786a124be1dd2389c5ef1409177e2d1867e873b1c2438185eb0be2280a061c39d0b2a1c0c38487050e0e2b542c28577069a0ce406185df0b5219fc12e845d006a217c08684bd12b62b1c04e8693182d030e94d928f0e061c24568870515ae030c2f689eb073a16541a0834b03ce1c4c38385890b0a15fc1a683470cfe19f4075825d094600fc1b083b50112060c10d926681874a3c1ce87070e0a030c2ca867d09160d6466c875b876a0d82396c7090e0e16ac0bc85de81874a3c5a5870306960d1c1a08339181e030c42f80af17d11c4e38192a111ea4a3c3848ad10e0a2b5c1a0834b253607bc4f585ed0e232e1c5f480d918751c36389871c8d0f000c5a3439d8e0e1c0c56a870915a21a1c4d085b925364a3c1ce8341069607bc2bf8577069a0ce422e8be501d630dc606810d10be00fc057895b0e1a2d1a343d29b251e0e741a0834b03de1c0c3838ad50e122b442bb834d068e0ce40c68687154a16dc61b845d181a043400d895b0e1b01f40798bb88d0f4a3c1a0834b253607bc2bf834d002a03ac01f439da5364a3c381870715aa1c1456b870915a20d2c1a389eb0bda35142db85b9154a26840c6801510120e7447a80412541179e2d181328bcb16241a6834b002a022a264c72d0f421c82211c70f0f050e7606b81a70bda00940228b8685cf179c2c785e4820715dc1a6833902190166350839d0f2e1e143ad40358e061c24539870714ea016452b85b708ce1c1453b86f90afe0d341a0803513a208fc2f682e70caa1dfc385879f0dae149495440358206165438387050e1201642ee867f0b56179c958870306960d1c1a0928b025a00040f7803508ba215201ac0230e061c24539870714ea016452b85b709a2119c37c82a10d421e4c3868423022e1c5c46680350ff2091403d442380461c0c3848a730e0e29d402c8a570b6e13443828a770df24ae421185eb0ff200e452c445d8b0a0d341a380c082071c0c3848a730e0a29dc958870714ea016452b85b71a8a17ac52c85ed13a213442c2834d068e1174011803900761fe4466810308451176381870914e61c1c53a805914ae16dc5f2857f069a0d045c080ef119a036461b42438b420d8a081c2a10182215202cc7070e0a16242c281030002016412184c9077d090e38387050b4219f202cc589020600042c28059077a16d434383510e061c24539824314b2118c3828a770bd6148437c871100460fbc3af87610e161c3c3bf87a50caa0ca436b40598d0e0d4495887030e1229cc3828a77048629642f58b2308c6148408180010e0e29d437c834b068e0ce41d18d450b7226340c6818b0b620544388802307de11743af870b0e2a1dcc3bf856f00b21fe4020824500ee073c95740598e0616241a6834b0112017402c92aa8e231c0c1218a59020600042c4834d0696022c96087f88d0f16142bf84a28487040c00087090e0e16242c282430d0e0d6c1df91f70b2a177a343c7030e1229cc121898d020600043828a770b0a0d341a386870bda274495a87f900061e02343c7030e0e29d43848a73048626342dc92b11a8a193e2ca864e8487040c00092b10e0616141a6834704862fa40628855015e303a327c7070e0a19f2121c10300024ac4381870914e61c1453b85890b0a15fc2f692bf13a24ad43fc8243082a0efc011803b0b6a2334211845d82060004381870714ea16141a6834709aa1e02211c7050e0629dc17485250e1229cc235824502321c1c53a86f9069a1a843c887930e161c3439687170eea038c03b856f01f6011c943893a84871c0c3848a730e0a29dc2f689d1257e040c000870714ea1be42c2857f069a0d1c1a0835106b62984266851d048616d435087910e161dac24e80c510aa023c92d42438e0a1c0c53b835b0e0e0d743848a73020600042f689d106960d1c961818c82074ac4381870714ea1c24539870514ee16242c2834b068e11742da85b9131a040c5a583bf031a17b42f585a513a22964096835b0d0d040e381870914e61c1c53a845d0b7226342da92b10e0a29dc37c82430c9e005c00a88550ff2045c26a846b0206296429085eb2582008c03d87150e2e1c6438d870b0e1a1c3c388875f0e461ddc3c383ef07da02dc2b7865106a2108c52f91cb14d612dc6ac52c18e061c24539870514ee17ac9588b87004e4b1a081c7030e1229cc3838a7508ba16e44c680150ff2005c42a864f04864ac42c4857f020610541ad835d25824b144e88025258f4a8446652c58e061c24539870714ea16e44c692b10e0a0d2c1a081ef258704b434352c18e0a1c0c53b870725621c24539834b06822e1c2f6868713a204b40f741038e061c24539846b0e0e29d426a81170afe0d341a0802300f61c5c38c870d0e1e)) (q (ReplayFast.packedGroup 6 0x5ae14f816a88bb0fec01f40598ef61c6a00bc24508d601da009c013113e1c1438185850aee0d1c19c80170e5a01641d5845d10de130c14787ce818b28fc0f24059868e1c14381834d0b0a118c00980170e0e1c143278703157a000458b81c50df216142bf82a1254e016200bc013018a005c1d187050b0a227c38384678afe128c33e40c58e0a1c0c383834d068e1614062886f113e15dc25e867f0992097453b40178e0e0d1c009889f0e120d2c17385dd0b5628fc0c14013869a15fc1a080eb0e061c143838b17038a16242c2801308ce0efc55e85b7002d119e00987030e0a24343838b17038a16242c2857f0002119c15084d50d3a16dc2dc8abd137e0ee400a839d1036008c122846b15a2023c2518afa8d3b004c00b44678e0a1c0c1a68585068e118a00bc7050e0616142bf84a310322bea009c7030e0a1c1c58b81c50df20d342c2834706a2004c55e8017000201641508463818221ba00bc1c50e0a1c0c3838b170b6e2f941a68585068e03145a3846310dd004e3818705116629344868707162e07141a685890b0a0d1c00980c5077a21bc1ce8017008629644df85b917ca2d1c231c0af1819005e44f87070e0a4a92009c7050e061c1c58b8013053e0a844df801710dd004e1d280010e0a1c0c3838b17038a1be42c28577002621bc26a84630b7226fc00a881b048a11ac233869f09762c3434e8ad706b62bec0478bdd119a2f5a34ec1150a46009c03d871d0e321d643c2877d0e4a15bc25b80b688cf071423582450e0a1c0c3838b1709aa04543c987990f2a1dec38b872700f602e4013808f15ae0d6c57d44638e0a1c0c3838b17002621bc26a83a5000204540e286f90b0a15dc5f28d2d0d42023c3c9879915f61e543bd835b0eea1c9c56b80b708c6148c912846680270e940008115113e1c143818707162e071437c8013002e206c4df824508d616e46968cf1119a1a743c9867d0f2a0d6c38b8ad7004e01ea466c7050e0616142bb84af08cf12ec586405988ce16dc26880589167227c38387052565227e2ca85a10e0a1c0c3838b17038a16242c2857f09462bec40c85b70b722af44df83b9077e005c00a800110de206c12281c508d61c143818707162e0a84266834d0afe0d041ce802315a2023c075890c90332f9466a84951a591f3e2648a768f3f06cc630472f8a4a233439786d68ed70e941b044c98e0a1c0c3b584c916191cbe3d387118ef61cba2f2c3a5003d13260508c16873b1c1c38284c92536292c2bf8341069a03b40e287090e0e1c1438186f911be241c30a80c308c60e743888b8718ca242c48688b3103206ec290823f0f9e179436b470b8e121c142c785b10b5216b43088c991926192c64a45e58f3e1c2c3bf86550b7216dc44f85e511dd292e2c791e6920f16242bf88df14ae483420a48df96b21642447ca05120e237c066888e940b29cc4a780c91535276e61e864b186d1a1e0e287050e06243448388df0d6a17ac6ae44c993b64a5490787070e0a0d2c19c81a3034a2d6433e85910b6216a42d68231255a2c5494d857f06820d3407685890696292c936845d003e022c26486870ff228125acc34b0682168c2cd81ee940b2e0461b80d917c9276e4ed89fd8e0a1c0c362920e93b715fc1a0834d01da1c0c2bb833916b24a6c4ed89fd1536237c064810d129d27f61a0929b0afe0d34076870313fa241c0818a7293fb0d041a581e50e0a1c0c1a383390196243445986b5198e2e440d88c7293b70d041a581e50e0a1c0c5ae8c23188a30740d88a0513fa1ad44ed4b598e0a1c0c3634b1588820f52589c0cd188920a63848705018618541ce88289613486c32a4af9874a00724c8c1c50e0e1c0c54f85b9132129ce06580c712ed292e1a58341251e07ba501c2bf033124260658c4490531c0c1a58341170e07ac3f6c8190f9e00ac3f64819804e00a44594687838a1c1c3818abb10321e0c4de44c9838a1c1c381890b113e1f3c3438828838b1c24381857f069a0d0426481c501de24224bccc2f07ca2d72436d29b03ca18420e2c7030e1216141a68347038a030443641c58e061c2419c8577038a0d3408689790b0a027c25f8b08838b1c143818709162a0ba429286f9038a1c2c3cf8a7309922d6452587030e1213241a0834b253607bc50181bf17ed292e3818709038a1c2c3cf8705162a0ba429286f90dad26e60158b86902b16941b14781873a030a0e2c7050e061c2458a82e9022a13243838b130df216242c2834d06961c843c887811496117443684d5054202dc05a8001011e022c57c8815000600144dc8ab723ee048c0968a03004a07145dc83be838b08f41a8835b018611940e251f78df20d2c1a38bb903191e0638187070e122c4c390878108ba21b23c0c29b022a135404680b489931c143818709162a1c1c589802308ba21b408b84d505421e0452591f724b613228fbc7090e0611748fb4c0f8b0a15dc25f47818e061c2422e886d04ba303c3c080348e6f1e1439b47818e061c1c3848b130b0a15dc60b84bf0f014a2619780b70ea21c8e3ca872289932424292808d119a132405a52678ea20cba92dc57f069a0d0407551f790da303c38387050b0a15fc340867f19c316842514c0f8e121c0c2bb834d0672097401a810d013a25e25f4c5990b212ee62da86a096471a8456ad289065d2b4608b80b900f6) (ReplayFast.packedGroup 6 0x183c30883ff0189260651a89810b7228ca508c4b906e527561a58339147208ac07685b506820b5402d87030b6627545e38bbf14a62e624eac57f0aee110428483d481db27542d580ec940b1c0c3838a9f0b0a15dc01a869309862a4a4eac34b067228e4115834105aa016c5028a4b13aa105c381857f0aee284452c8a130dca14245c04a5994b21b943144a118e0a1c0c62082bf14262844357920f141d27561a0833905aa1c0c4ea8a9d1932307c37282bf15120f3454d84fb191d2a764ea81ff0cd634da502cc9f1ad2354450285a9159616142bb84bd113d2a260e280130b1e1c24382860f018617ac94f4a53857e2e7c5e18ba30dca284a51cc05b14a628e2543ca79150319a453ec66d1a7529e66b4866b1a8503b60768d5094a7111c525d20f07a928e65e386691785282e4c485b914cd269e4d289a70b6e264a4dec7070e061fe44de4a059aca07fc64f489f8e0e1c0c44f49db95c2187456d489f913e276c348868f1411276e3818707113e00d43498a3693b3105c1e549d59ac207fc64e49af8b6e26ba4e3cb010d622c0a4c6cb11136e16f455a49798e0a00d452886af14a51c2e35d86b5002503b63348d4c80b7016c233857f0aee142c1a0833905aa1c14076870b1a4a30bc15f89791a22263456b89c6931b34641a583390456050c525899092f334641a583390b5608ac4c68d208e17163c38487050e1625e4076857f0aee142c1a0833905aa1c241a589d50b5216c411589c717021b946ac8d4d1882192c15f8a7893ab25e4076857f0aee142c1a0833905aa162422789d513b219a48fd49d586820ce416a834b14b20afc61d8c2b083e189c4ed85ab045631044c6c6e5138d25e62c787090e0a25e43858d5c92f3066c0768d65188a15fc2bb850b0e120d341a5833912f216a42d88d510456192c51c80cd021a24b24bccd650e0e1c0c2c485850aee0d2c19c844f253a189c3258d510b5608ac6b48a2b145e1a3c2618a2481db03b46928c2f100b0afc0cd40ed8afe15dc285890701da066c15f897881db163c384870501da1c2e3088687834e065a076cd5d0b5a31142d380ed0d0e13e46a14687a46a34146a885890b0a47645c88687077233941ef83891541016e02d84679416331a02dc57f06820ce416a858f0e121c1c38285850696016c38584670c2219f451f81e5131a128a385c57f0aee142c6928c2f1a320afc0ff8a77190e2d744ec446780b615fc2bb850b06820ce416a87090b12201423389d5140a07fc53b89d9089e2d743858c1f14f313f454a4a058e121c146aa8a7313ae2a542f68a9893cb163c1b049d98e0a1c0c5428a890d5e2a1a4eac70914b2064415f81ff1876307c2d585b116ba276c615841f13e120161a0834b2536079a233c05b03e22f1c6b281ff193e2d74081806880b7016c402898d0b1e1c1c382858508cd20165ac834106720b542d385ad120e07c438487030c8a105c02d80ed100a274e1eb83c693731ab454c49798cd23102436c4af1a8520162bf85770a161c142c485850d0e0ee4402886d137225e46888ce91a2a33341c489d30be229f24bcc979033126e638280c315021abc53f49798e121c1c4bc84fd152a2a5c53d85ef0b6e35124bcc64f187521b62c28589077234946a88d051aba33941ef838914f120162bf85770a16064440282bf185e30ec61383df157a030a402c5850b120ee46928d511a0a357467283df07122772343c58f0b1216141b091f10081193e1ef8c2681db0d041a5880503cd016e1a583410b1e1c24382890703e21c0c322886d0afe0d041a680ed0aee142c19c82d50e121c142c4834b03d6104402d864f03221a1c4dc86af12f22a7454085ef1a2926e638488d7152a29fc2f789b892f31c1458b86af15011a1e5c881b71ab9193e2c4857f082215dc28587050c9e275c4ec89d5162e1abc692464f8b1215fc2088341069a03b42bb850b0c9e25e458682bf1a49193e55e89e51212229a02dc5890afe10441a0834d01da15dc285833905aa1c0c32780c30d0e016c5028978947734dc3358d60938f1c0c0098a3b0d6a284a3fbc61b0fee012c49649c3938e186c4e14b818e0a359452c8ad696bb16242bb85af0b62113a5accd21168f19ac6864b17878225e427e8aaa961b0f044bc82bf15552bee0e2868913fd2b5e50786af14212b2e13d813e95930e241aa4abf97160f946aa4abd93aa1aec4f2497992f230ea555cb9107ca357253bc6210c3e0712539cc3d09fa359252ccc3d057e3592402c58f147d1fc63f88805009e1f5a52bc2d30d89293669286691a41292e3728d20942b012c026892a941719b465949e395962b242f689e4937f030c3848705157e186c4f185ed158126362c787090e0a101c30749078b1215dc48385ad08a1243650a8aab0c3a2a9a3ffc9250ffd242e0798056920f1c24381834b0672191431f85af045123be08a808f053a02e246fc005047a009456848cd8cee1642459c5510ded227e50591f3146921be23f8259011120a623a85290b19194e380865281df0474077481b85d21b5240cc55f063e1bda3adc5970eb51f3e2ce83608f2716741b2472d89b21554237858c8e4f16c42d682308e3b0464013852301c91c6e08a82e5004a039238cc2a109aa15bc4c680b48d3b1374060464f8b1215fc1a5834103d6104441444c984360692231c59f2409))) (q (q (ReplayFast.packedGroup 6 0x129454389090d16054c385889f02763272385c0eb0b620d1c19c828e8d17016c07585b10b5a2a1c4848103008e0ce41a582310b521c2c3fa88c912f61a2a464c7070e06324c64e895d13022322345c7f50e16016c07585b10b5a2a1c484804706720d2c11885a90d1635344ae8427149634824aec7090e0e25fc51585b914511a2e3fa870b00b603ac2d885ad150e2424081804706720d2c11887070e0625744c0868b1485260638487070d1e186c51e495d8e0e1c0c517868f145523260e28a430b72261a3fac05b01d616c42d68a871212040c252804706720d2c11885a906ee260c6498d4d1596227a385c0eb0b5a040c6b08d370966304a081c05b008e03ac2c285770206257425f805b0b6216b4484804706720d2c11885a90fea016c02385b106720d2c2d682310e06242451b8707146a1c2451985a906ee285c2db8c931a923534372897b1aa1040e02d804701d616c419c834b0b5a08c42d4834d0b1216142bb83470342040c4648185039e021c4ae84bf082e1c2a4aec34d250d23262c28577097e040c02d804701d616c419c834b0b5a08c43848703119229dc519861b146d2326081805b008e03ac2d88339069616b411885a91a92260402780eb0b5a34dc02d8047069a15fc2bb8a571aca14249438c3d028b13ec4b5410380b6011c07585b106720d2c2d68231034216a42c792ad00b6011c07585b106720d2c2d682310b5216142bb8103097e1c2438389a315b62b744ed85b91a91040e02d80470b620ce41a585ad046216a4381837706f223246498d491a9a082451b86e514ae3542075c9d5069603ac2d7833900b6011c081822f0b0a15dc25d858908ae05144c283d5156a27f20a2c5af0b561c24383870315b62b8456e89db1ac2352434885b914b605144d1471395362b82385c7f5009a013c3ec41038b0a15dc07584bb0b12016c02385af08ae295c389920f02060f544c289d5150625743858b1315b11c4e52b85850aee03ac25d858900b6011c2d784570b56163c38487050afe14241ea8985139e27240ce861113de26f44d7886d0e2629b455849bd8e1626f46ae49c98b0a15dc25d87050e0627245178a2d144e1abc43649cf8aee15fc284858509761c24383870303e227244368a6d15ca2b8c574868f0c3a35824e4c9db0e1635924c1c7071305269e3848707134d21b6682886d1ad1241e4838c9c937b1c243828adb15be17b44f649af99e235342578d2c932319b46b247f5808e1c243838703069a16241a58a25146628dc51a89290c36012c6a487f5130216dc0448015142d26165058aa119f103ae0758c9d1a7625ec4d74983930626444c285b712f926be3368d688e1715fc2bb8509152103ae2c285770976016c023834b06721c2c11480eb1212227c13d89af137a47f448349af8e0e1c0c51b86891469242648481fd041232fa484ca7518f1241e64184af191d232638389af14e103ae38585850aee12ec1a38339051e03ac4bd8a0481d729f41a6857f0682241c90780eb1392298c4e388c91212293a483ca7d0b1e0adc51f834b0672016c0238229113e241c2d3858f0e121c1c3828347030a294c3088a6f139e29945348a67131217b42dc8d4494df016c5378c7918923254544c1b3033129be0fe828517f5294e2c787090e0a0d2c1a081e703ca0ffc307470b8b1e28fc3854a0b884e10b467449c9940a262e142866b18151c2e2bb805b008e163c38387050afe0d2c19c8a6f03e208c431d870b03460b4c28483d523ba15dc1a583470b4e06142c284bb14fa262c6498c0d136b0a1409f498b8e0e03b45448a0b0aee15fc284870713921a445368afe8e170d2c1a3805b008e0ce453782310b4e061431d85850aee12ec0ce9295051e483c1ea89b50e1635446a18c451a4a13e44c549b5939229b44e38a530d2e26d467849c9993e0a1460d49bd99f212bc69b49af8e0e26f44e489ae9543108468c4a71937a2acc2dc899494df2ad40d24a6d94da4af46194a6d89f613dc617498b8e121c1c5378a6d0b72262a4dac7070e06071458785b9136925e669b8d61193216142bb834706720a3c25f8aa118251c2e4bc870b0e0a00d44bc86b114e12ad62c791e880b7016c543ca8714af1c0c3828a569563192c57149ef8e121c148ed8d5515ce2b8c2f689ee95271c24381890c95231c143818adf15c21abc56c49c78e0a1c0c4e3870b15261abc5484aa1850a12cc5314a738bd6030a3c0cd211a2a1b943c049e38afe15dc28587090e0a355468c8a73157e278a54fc15305cd26ce4d98d04953b13f41e549c78e0a1c0c4e38a8e94b3036401649838e121c1c4c149d593aa296467e49d594a627524edc7090e06276c512405b8e061c1402d86c50b1e1c1c8f34a9b94b61a4456e4a898e121c1c582869114c929f65298a5999da12cc6004a53895e12e460549bd8e1226f251ccd1114be0f2a50dcbc30cd62ed2509c4b106e528163358c8e88cf47b4361405b80b6119a4c6c7090e0e1c144c649d5a3c234ea4dec9ad13922ac23fcc7070e0607143fc89bd0b762aea4d9c66d19d926063848707130126462dc85bb1435260e51e89830b7a2862076c7070e06071458585b9136503161e6860e80b728e402d834106720b5407689d50b6229e451d80c5057e29f43728991028a2812062c58f0e121c141a5834118821b940e2864b1876) (ReplayFast.packedGroup 6 0x30ce0ad813a98571b0c27583ca984f016c1be4c2380fa04340314c1f83ae103260ec1a7024d306e2208a92982f054c0934c1380b61c24381843f0c7d30360ce86c49817056c09e4c01841204ea3fac1a500b61fd25fdc1d703412fde02d8be58b36164249bd2b70ee12146428809f126d1ade35b8d5097bb0a3c1314b9f840607fc5cf49cb8e121c0c4e54bd782e2053235bc6e51a991ace35986b70025272e4fa89c3139527d653b87090e0627c430e89f495270ffc1e84a1d8e121c0c5498a771432186c50e4bc78b3e16425e1c34b068e063403e925b007d2efe3d386d6977318f437b4bb585521aa25d4c24d0cc52e8e18d810e97332e945d4858c972301a40318b8b8496022a4e3c1f1138d2e0620f83c696fb1b4c5aed2b70e9d2aee21382031576065a5acc5a70b2128ae0d38a2a962f25fc0cc4b13849e07aa587c10d00d12c361798247069d2c2e2d6837c960b2df45bc834e960730cc618834e96030f5c3b54aff8b02162c08e8121081600fa578c4e301812bae129866295c316ac5704ae9a4be1a82208c27b0279020e041841094db12cc5364ae78a5e1042572c47106f92b8e2ac84be95c305cc0a64adfa4aa1baa56ec39713f92b660be8ad784ee179a55fc383094a0dfa55dc3c70bde189a55ac3b524992ace0f8819a93b7276c1aa4ab183e2242a554c6c90d8a0c644594a91952200fa553c42111bf237c1b74aa183e204fa54dc03f048e2a4617b81e693b70e0c4ed4a8785620612541c5a106c129f686681fd1ddd29d61da8a3294e31b342fa4a6f8c961702536c285015529a61d2836294bb0e7c1be4a5b82b2049a529c203032d290e2d48a4286d7107c1b54a4f882e03c40344a4b83fa04fa521c3a306fd28fe2cb8590947b099415b8262946f13ac1e44a3583fa065a519c07d003928be1c883709457054c0984a2784f6054c0a74a2588420f1a50dc0af0151285e36685fa941709dc0b785e6940b4adc36949fd87be0d524f7c1b3139127b6132868293b723bc1be49d587be273e24a83589393059c09349c784f605424dec4a5082e0e024d9c227029926be0a889a783e2065a4d1c153003d262e1c1841706f9261e3248642930b01b40184983824e26060cb815303e205324bfc1a7026925ee17681ea92f31de43d949638b4a0d924aec1b707ca17ea477c417078d237e1e3838307ae0d82419c3a50035206e1f283c6903310841b947f78ca21eb621187748f4311a446f478f8c421fda38cc1170e311cbe08a872e8f1b1bf495c478b8e0620623c2d27910651dee26788ee8eb31bf440d46a18dfe1a82071c11501c5039608a80e48dd31bec37446eb8df61baa03ac11900e91a7e37f869e8da31bf4368407b823201ea03bc11900ed195638086548173045c05c40b5822e02d205bc117016d1b4e37e86d28daf1bf436b46cf8dfa1b3a36ac6fd0da9194638086508e7b1d6439e475d8ef61d72399c77b0e651da63c287688ec31e143b047778f421dda3a5c7a10e951df63d6877c8edf1eb43b7466f8f1e19ba3bec78b0cdd1dde3c6866e8adf1df42b747758eee15ba3b9c7750add1dc63b9856e8eab1dc42b7432f8eaa0cba3a9c753065d01e608c8078820b044c08248b38e0622ca484c707249d1a7608f869c802f046400b49078e024aea464c4df24e9227e155928a88eb11d4936408b8242022a044c1210111021e090808681d3047407440e7823a039a086c11b0219199638486648cc71c2433146618e12198232fc7090cbd02fe08f80be8183047c06046f78e061bda354c7070d51043e08d810e8deb1c0c37a46f38e061bca378c7030de11b8e38286e290df0484437479585ee49723a8c035194d1cd62d791d482d305a419787510f2a1cd23abc32f0ade49843ab486d8a6e102a3a6c74d065d1cfe19787590ead1c4e2d6844d0701116603e804088a701f4031423388b215d4229422d845a0cd41194463885a242a0a2c7ad0e7d00d601a805b069900d652b8035136503b610d8068806b118c0768a57193e05146b285890aee1c4c22b8bc7085a00d2389c05b04361a2c13081a4806b16142bb84bb0e121c1c6b48d5110da00d456e89db15b616e40a089a2806b00d438387030e2514160eb81a281db275444f80ed0a0a16142bb84bb0d56232490789c691931aac0a2805b0b1215fc2bb850907aa115c10d87f584c20542345c21b02a114162c28577097605142c4844f13aa15fc2bb86ab0a0a1c0c548841f1a4229b43728b0281db16142bb84bb08c60d2c1a38c93193a241c37287f501d9118e2318a5714f1118e34584628ff316841dc468b8aee2324355857f0a120f5420b89d506e5118e678814519f21aac40681370b1216141a5834719fa1a2c37284630b3a06141dc87f89193051409b85770b0a130c2bf86ab0a16162422787090e0629b44ea897915222c0c30d8afc913f0514948468b99f233f46788d050d161b940e2480d80b616421a6c5950b210516381805b0e1219041118a57069a4a1c0f891d5143616142bb84bb0afe14244ea880d1a7635a460b8c4101e60512406ca05131604fa3fad29b03091c2e4b18049101900d638387030e162bc401a470b8d1e1a5c52e468b99f2192c67a41038e12269c08185bd0b722a9a081c7090e0e2bac2dd8aa881d7058409e405b80b6011c1a5833901d616b42d882310206)) (q (ReplayFast.packedGroup 6 0xd2c1a385951a220634325845907360a7c5ba43998b1215dc1a5833908aa08bc4e5429f97ee1a1c68a83eb0b423332061c595018507160bc822a81871a1c0098bf700b61c242c4857f06960d1c2d085a3081606340c285bd053e071465d8d5519b20e645b28b87135e0f848e680c3138218744f3439997ee35146aa85890aee0d2c19c8459073211541178a1c838b168c2d081c518d20f1466e41c58be2192c0e245f18b46168463083c519a90716009834b068e168c0c285890d0e15fc5fb85a1081616f414f818d0e1215dc1a08339038a0e6c1ef83e5189e328c5b781b308b2115411789f5138516f6009868717ee16242bb834b0682079c2de803508aa309a2decbf706820d2c5e181ee878b1c1c38283c50d02099400984cd82a604a21e2c48b23bd0e6e009834b068e06140c6868717ee1c242c4857706720a7c4f38b6508b2115411789bf14ee28821cccbf70b1215dc1c4839719ea2d2c613845908a90a7e3438035184e065639a81a08207004c1a58347030a1a1c01a8c270e6a1fd2009cc45099a004c4c8864b0d660f7c2ca85a119a9004e4c883c500261334622864b032a040c3838705053e0b9c5608ad306ea2b1434785951a990b9e3438bf70b1215fc1ae840a853f0f140098991099a18740ca86870e121c1c38285890aee0b9c14f8aef1376290455c845500ba00743c18816853f0f143438bf70e0a16242bf829f154a2a8a14fc991188a133432583c500261874326819502060d9c34384d107321d743cc85a10d0e2fdc38285890afe102c4cf829f0d410e665fb87050b1215fc2bb839907360d442058ac11446267c22a805d000e201a266c5890d0e1c1438483c5032a2bb43838b11002631145fb857f0b4216542058acf10121a3c58384cd23960f7c4c68cd4878b1acc0ca8c4513be16f438187050d8613ac0e286b30d0e2fdc2d08195188a168c384870706960d041e285f110121a244ff8a5703cd16f60e285950b121a1c2bf8bf70b42102c62289910e121c1c35b86ad19ca30bc566899d0b7a0d52359c6871a4213363438b46832b16844c8868717ee1c2438285890afe102c0ca80c3099a186c56741958b2a16242bf8991032a109c20b8103188a16142bb834b068e0d0419c83df07ca2e645b78c2718460efa266c991188a1624343857f17ee102c35981c50b4616540ca842714ee105c081805b0e121c1c4ce8acd14420df41c184cd0df21a2463846f98b121a1c2bf8bf708161c242c2857706960d040ad8355173231f410d81e7194606cc4f344cd8b121a1c2bf8bf708161c243838acd038a1a246a641959322105c0818c450b461a1c02d87090e0a2c8462a81950026186c2a389b706fa0e0c3a88ccd0e121c142c486870afe2fdc2058acf07ce0fa43838b11053e13342458356899b1c1438387091622004c37c8af7099a1de43cc86890d3d1d463438597074a34440b38b3c832b168462289910d0e2fdc2c4857f08160654359c61b14e506560e286870b1215fc5fb840b188a1c2438386b30be2065456646b3838a1a1c2d18bf706960d0435981e70d5a295c69246b3838a1c2438389ff032b1a1c3448d20820731142d1868713221c1438186b30d8a0adc0818a770f3e1d440d981948ea300d4655841f0ea11e7e62a841f18a5040e2d1834106962fdc01a81e70d0e16242bb844f188a264438487050afe040c4f98aed0c9617bc560840b0b2e1e7a081c5a306820d2c5fb803503ce1a1c2c48577089e31144c8857f13d217c44df840b06ba165c081879f8f3e32da4f4c7030e0a1acc36184eb0b460d041a58bf7006a079c34385890aee113c62289910e1215fc4f8864b0bd626fc205859714711ace3438a4d0b460d041a58bf7006a079c62289910e121c14359841f253a1d4462981b313d2004c30d8a0093d31a1c62289910b2a30dc52f46b38b460d041a58bf7006a079c34385890aee113c62287090e0a1acc61e89f313e2277e2f583c68d671acc1e5499197ee35543438d190e121c1c38285890afe0d2c1a085a10b46337420583df0186358433486891aca2b4c5668a570bda079c4f446878d0e277c4c88c13006a482a4c8c68714f2264453c89df14ae32fa4efca7900b61c2438189df0d0e2fdc94b89a7036628ec2d18c70947719ac34349e1882e0dca3cfcbf70f3e35124efc64114751a1e53c805b0e121c0c69b8c130c8200d40f889df0d0e32ca4efc9df14f234dc6098035196633b45fb8d310e0a16242c28a810b6a16842d183b919a231741c481b313c1277e53c8d37182600d46768bf71a620d2c1a08a810b42168c0f38cd113be0e242f5835493bf00d46598ced17ee34c438485890b0a2a042da85a10b460ee46688c5d071206cc4ef4a818b2a34b253cca8115f61c0c38286c314f12bee62287050e0615fc2bb85090d8a295c15b8afb0cd633142d18a8918e12bee5fb87090e0e0d2c1a08cb31a7616542d18d2d03ce317432581b315f530de3258c36929f1abc4a74c4b87f60f425cfc1e7007927d65fb805b06960d040f889f503ce07ac5eb91f5173d31260e78130988b2fdc94c4c418d121ba261ecbf706960d1c1a083391aba31cc0d98cc696d728143b84b65a5462dac62581b716c92dae0d981bf16d51cd62c485770e6a086c22a4c2f9a4a0f7c672464f8c9e30ba61bc6ad038930ae38287031855) (q (ReplayFast.packedGroup 6 0x32ee18e86390ded32de12381ee996714b43a84cab858e068a641c1b1024d2af66418abc994f045c08984b1014d328e1018626993f1cb437b4c9d8ab2043264cc2510115325624f84a10b19324e1fc83d2991f088c0d24c87a52618a45854c8386fe11bc1c04c7d87a611b41ea4c798db21b22639c62d08e21992638c3a506fd31a610f8211069d319633e82af0d0931860d286cb043e088c37b4c5d87a218ec0d24c558e0e153c1e94c4f8db2166c36486c50b220c7431c88b293d3488c16983d5189e27a43654c5384e2098a627c2d115021b2a624c5a90746165c2f04a6b84560182532c1bf024d25be090811d007d179e13a85e692db048408f801a90cb046c08f8a6512da027443248678236047c535896f013a219a622c66b178130f625784b1182930ee2c58581147e16442c98414986f048408d8062985f048408f80189857048408d8c278882018a611c3830035304e5e286691781303e6218669187d2fde090811b023a00fc1e680629787348c3348d1c977309d43424b99994a0e2c5994b878e46499a5bec2e90da52dd62c385790b62130a5b2c357012204a25a5c08f06ad2d1e1cb8389166d2cf616486c496430a9c0a74b119baa37c41c48dde961b0eac1be41ed990a0a1460141e983d20cf40f64b078b262d6257dc42d23f12bbe122846b0ca52b1e31986f6898b0a8426a80b7158e01e2260c4c50ae61302576c04906120412572c2a5049205040c5455f85421a7a087c55f021d27961fd89e495a7137c26b837e83b707840ed834e83b307640ef834e844b16c41128061062e0542567c44107a117c61ba85f106c214bc40a4acd93fe2b9433246678cce2b949354ac5849a201c4ff87f8936716bc4d94ac1888e0f42151c14f062a0a8c0094abd877e0dfa55cc52b0dc52aae37186849403073c0d081a30d0e280253bc53514ed2a960e781d108292a8e2b884148d83154436086f295030c7418981a494ff13942708814914b0c544524a798b4a288a53bc7050dc60bc40d14a5f94be0f42539c63f0c8e093493545f18be2155440a84d70b19297e2d2896307a60d8426f854f0a4e11bc2c64a5787a229361ea837d070218a62a686289477192c2fb4a01839e31245008a3b026929060f881a09447068c0d08131026a288c1758a4094770bac51d4a41861e28ee124834e947314dc0774a23826a0aac0984a2182f604ca50ec39706a928060e78c49055604d24ffc47b0cc927d62d7822702a1104e297858c881f104c2be840e93e70bbc01e49f187160d522e8c2b30ba206324f4c55b1771278e0bb814893bf02bc00849cb8bb606324e1c21b0b5e26364c684c8937f0be41a749bd834a0bb40d049bb841e095c0a6462989b218a24cfc40d0c250b2e16581a2933b075c02043a187ee0e842c649918b6206944c6c14d03420c34152890e92a3069448781a0923f109c1e549178aba157c323490f849e0bb41a748f58292229618681a490bf048408f885e90c30364595485f82e20062414c1210236205e10d8060901b0e0c01048098f7e02bc3358bee8f7f048408d811f10c21efc0258836900f11c431a824d0cc91fe62d8837c8feb15d42be85068fcf163c30b861108ee19923cfc47b0cbd1e0e2ac810a8f030c442a9810c8d270dc4349813c8ebb01f422c803f0ea30bdc93f45ed8116092c0d0423f8bda08fa3a3c4db0d511cd626b84be8e5b169c1a6456b8aca15a42b586b106062df2071c525256e487c39c86d501c60afc0e1423f847e194218cc55706321bca384c1a503420bb412881ee8e0f0fe41e8470585f2183437147038e06009c01587e68e07229401487c88df309cc13146b789d203022e7c5cf0b22171c31786648b9f17fc2e7926a8d6749ac2e3834c8d2f101c1b0468783420c3c0d1464f8b4e195c321464d80ae26f4055401380262c32314c013105117c6009872c8ba7004c4a845bd802649f22c6c0130b190d3e009834e8b13199432f824d0b0b072c0d0457f8d2e18a22bbc3d7082e0f42233c7330e8d0f160618974873b032446e439b8a960c2c942439991e625640638a7e806b00d4453434b90e6247c0658916868f01f400d40b181621d5a1a0c1f102750ce616e875685cf0f7c1e340138026203214fc90f1312027c41f419582a604ea081c1b3024d030e54c80c71209004e00986b280b707c461940138e06016c38480130c7e105c1e3870300b61c24009863f082e30ac34381030b42030a081c7090e06016c009863f082e1a1c54e85a10c9e1c0c02d8709002618fc20b8a9d17ee30ea061cbf7185e357201ac0c91231004e2d180c30026174c2c485850ff21a1c381870508ce15fc34380350682004c06185d317ee0d1c1a5818d074a079c00a82e70706040c93f8044820715fc2bb850b06720d0416a834b17ee079c5b2839d13c6040c0ca8ce515560d520cacbf70dca217c55e410397ee1e04692403581860d1c009834b0ba600d408181850d0e016c0d08735181e0e02081c0130186174c5fb83470696063400a82e70afe0d0493f88f48187004c3438bf70b1215fc061812f0206102c2ca85bc8207004c061812f06820d2c5fb81e70b2e040a061c0c3006a1a1c009805b0b460a7c0ca837c853f0d2c1a385950309030e2d18687018632ac5fb8d151a3216242bf8c5503660e645528bf70d0e030c68a8d190026) (ReplayFast.packedGroup 6 0xc2c07c80f506120c1c44784c5141e294456f800100062b944c7401781fa11ac1228757065e0374070805914c2005c07980b481fb091407e4719848a135415082e90e3203f607e80fb01ee0cbc02c8a6119d91c66174852508d6091426a82a10eae15bc07c80f50e1a005c06c871884db15a40b5811f10ae047409087fb0236251c4dc8ae904da0a7414c898f148e33546888a95111e11ac2a5811f10ae047446b811b128e044433a86731516030c28f84cf16d515a60b5811b023a162c1a487010df62a54447866324d618ac1a6426d82d62c6c574826d023e215c08e88d702421fec08d894713720444197874f14c24adc4b9898f00061dec2b48a8a92e705ac58d8ae904da04843fd89b919aa25cc2358a949637046c4a3811d061618d2574c11d02d6235c08d894705c20ba45238673018525ce08f8857023a235c08d894702220cbc3a78a61256e15a4545851f099e023c3ab80f70169240e530805909a6272a2b4c67101861494369426d82421fec1208245131e335454a416b9372048408d811119b209b406382db0fb605ac2b48565099e134c26a896712aa25cc38b87370f621cfc1208245122a2c744b847b182360a6433a89308e6f046c3d48671170d1c5e08d811d060618d6688888e82d7046c13680c702421f6c16d8cd91372047431a89150006090414e87b1111e2c6c4b8846b1a2225cc2dc816b00f62ba438b416b853a0904001811b023a0cfc1a48023004a03641a580b903de1c94091873702d51e5e14e824100060cbc3cb805912052c6e090811b0fb604442c583490cc618c4346895f00ce24ac22f8a1505fe2c6c66847b199b20a74090811b018e1f6c120800305b604442c583490df60c0c3cb873f065e03643da805900f6158c23586eb12e218643314635823609b40638cd913721ec431a82a1053225cc4988cd512e2345608d811d018e344444781210fb611ac16d8587068a044433986a919ba25d436385b51ace1b4c3d287a708461de43738aee9a23161c2bc8345066e327e64f86a88c6b09b4063811b023a18d417f82fd060624ac49a8979111d34362bc83370e2125e62bc833715be344437b47118d921bd2346c58b069218cc331463584da031c3d8812102361f6c4dc8111023a0cfc2c5858106921a3411d8245125625c43318b1d0c3218d4319895512be223c36584690a8e1b8c3758cdd12f11a3613680c702361a344988cd902421f6c08887b105b6499c391832f00b2272c388873f0eda1ea4686867b12ce147c38e468d822209b406387b105b6499c3918cd9011a1a3405c471d811e1c741aa849c9a1b09b416d80c71372046c66e8b878da625d2591c18f05812c762c583490bb249aa4e5c00508d2241605c890381b201ea3d8c11b0e021bfc4b88cd512e51a3608d826d018e04843ed8cd90b160d2400289550d1a1c0435989708d1b09b408d80c719b204843ed800512aa000404682db0b0e044408e858b0e7e0cbc3b687110e3a0e64346896706b617341df468d8b16160428f80e5004610541a8849c84db33641a281210236044408e8349110e1f3418087b1120a1a343398671118623e416b82990122133c58e879711363354480824524ce1c8c3a180b904da00040028123139623a23cbc00304822e1c05c468d867e04743d889050236221c18081210f9a33642c5834912060a8426a8b2324d62404122846b1a1a1a3416c82d7115a230c33c85911a2a226c00185b90d421e5c13a870f03de008c03d4d15868a0cfc1a4812d03ce06140a181a48d1b047409087cd048a135415086ff02221cfc3a6879b028a1a842af85b90af20cdc37b8619023a226c09087cd048a046c44383450d1a232c68888bd0092083409b828e9a230d141a486390282484c0c24d0d823a1ec44828581067e33d636586e29647160419f86e30d962b7e2bc8337193d1ec608d811d110e0c0409087cd19b2162c36682dd19ea240c15084d50f621b1c56f85b5164608f411d8245115a22f4480863315d52c8e26a82a10dfa04445914adf8d9a0a8426a87b10d8e1bf408e81210f9a15e4088858b06920cdc9358901048a11ac39f8adf243a33f630c86f695bf1ea436686c713721b4408e83490b1649ac48085b711d21ea408d89b90bd60e6436985870af204742c58581066e147447c835b0dee102c1dc843f07a91ec637e811d02421f3408d8887137215e4088858b06920cdc6ad86f3111e152c3d885b524d62404122864b15bd1ec608e86fd02421f3408887b11202091459147b182360474443854b0b160d2433186190dd62ba43d84cf58d9a33642c3834519ea1b1c67e86a89a0b19d447c4cfd9372047409087cd19f22d44002800311d2176c44d4cf98242047c4b685db003133d63668579066e1b2437949b98af20cdc35586f3137133c6090811b0fa609144a448db823604744a580c911b50e7608d811d0739208608d811d023e2084064882e99db005c06c80b499d31cfc3cd869e99cb240c063897299bb031c292897499b3046c08e811f1072031c4134cd58b160d242eb926a9373046c08e89b9111d334603c870f0ea526e62c0833f0d561b8c66686af1371333608d811d0d761ac41e246af82360474357839d873a2532663c3fb18960f4c56785d306c10dae1b1838306d533160498358997f13ac1ea4b9f86920cfc08e8121173d))))) (q (q (q (ReplayFast.packedGroup 6 0x2d463c86d30bd2161c1a281210236047408f80cb019a1f0440e85eb111e1aec29f83031006223416e86d10f3a1e943d584230dd6186435485b5120e22242eb85d50ee621c2401c11b023e047440e86710ce6220c43b87f781222fca3b3c11b023a240406389708013046c08e86d30af20cdc379888f0b0e0d143548cd9016a048408f86570bae175401087eb0ece000c00488028fd7046c08e889b018e24523d9c587068a1aa409087fb023e215c05a86570bae17544c787738042000c3b3cb51169e1b945a6475f8da61d7c54b43c58da6046c08e83c48ebf046c08e8ce48e830ee400d47318b5e1bda38ec121023a1fac01388ac8e33169c51f46d3816a31e460746b5888e0f52359c349066e08a42d7822e8c5f162c1a483370c5e19942d5822a8d1b09143284689848a11ac3fb465387fe0f4a31ac1a7007917ae2bc83370de514ee090811d0079030e090811b018512ee0bf8130861319ac61f40b5816a0b8e19f8c3f068a0d2419b866b160508fe2d1816b84ea04d207ec427078d03e607c86b50d6225da07cc94f128d030e0f88060816b046c08e833f0b0226e405a80f9019a032c07e82e30c32030c44786cb06061b8c375888d0f5e145c16e8a0481870b8c30c80fd023a02d407c80cd0242046c06587c101862224235870102220c2429d816b15de1e1c11f877882d702d407c80cd01960b8c07e811d0236030c44485b50a76047408d811f103a161c1a286a911160a842db85b910fa21c425d816b047f145c289888d119a220a0b5c53b0612186408e812102361f0423582450e02047c40e81110ee61dd4391870f084602e403d8651047e22340b588cd10ee0244441423f847e17ac01944bb8b0e0d142c583490975176e95b86d48a770474090811b0f82161c1a285a70b5a16bc31c86370d5221d40338881111601345e08bab176e2e742db85b90d250c2608e811b023e207426a8d1111150b8e07e811d016a03e406681210236032c3e080c3111211ac1228701023e20744dc811105c6223428b82dd0da61e9c3bc84cf09aa220c44586751a2221dc44782990ad50b8e2c0833f0dc609b436540fd816a047408d8579066e14fc44786f7023a02d407c80cb019a046c29e88810a7e223c31b80fd05ba0b5c446887702d719e42c840fd81f202d406680cb0236047429f888f0a7a220431e887505fe186408f881d0a762214688888b054204843e080c3111211ac1228111243a16dc43e837505c503e6090811b0b160d2407c87d301fa11ac23489490d6624f207ec11b01f202d4410811d10f603f446d84d506121464088816b111e14fc2b4c7790f32157e344855e82d715e419b86f7061202d441080fd11b6135408d811d01f221ec28c811102d61de43cc82a10b160d242b4926b0b6a1a822b4c11b01f2186418480b5104203f446d84d5023a21ec28c811102d615bc394870d0ef21e1c15081210fa6161c1a2858b06922524678872d0ca6272c21985b9127a0004488818d077e0ef42d2922a897700040c69227077d10ce394870d120905ae05a80fd11b6046c07c853b09ea14f44a2894102d6252456f826d05c6046c1ba843f127a16dc68742e38b0e15e425d416b8b160d24318866281fb0c2408d80f9016a04740b582e301fa14fc31a4309823603e408e858b06921c0437d8949111e2b7c93542e3823603e405a88211372161c1a284d3127a1aa408d8d1102421f4c08f85db1222000c365801916a105ae08d81210fa6162c1a4846b08d2252449e85d524d503f605a811b023a03e443d851902421f4c41081110b160d243bc87710ade1e9c90f92570e1a1ca407e894924d633542ea8911127a090414e89ca81fb02d408d811d01f221ec28c81210fa620844dc8245023604843e9811d10f62df44a686710ce6250c497829905c2272c38e40f9867e160407e8cf501f2048408e80b501921f1c06188d908d6046c07e888f0df6150441089b902220e7436385171ab6358c3258d4f02d6236c15084d50ebd05ae090811d0f8e33e45a880050006233c2ed889081f3048408e80b501921f1c06188d908d6046c07e888f0df603e42a088211372044419f85810c321bac3d986cb0dc60e7428b877909aa236c3d792b70f66044408e85170da61de417184cf118219d446a40c38b160d2406140fd823a02d4064858b069203f406188d881fb03e405a85870af20d1419b80fd04da05ac64f88da82d71864090811d01921f1c45a804908d6091438085411042044426a816b0ef21d543a087870e6208343298aed0b72027409e416b8242046c276816b0c6e019c5d8426d8af20cdc37b40fd816a15e419b86f70242047406487c70a82208430c86390c7a234c025816b01fa344446d40fd89aa03f20b5c11d0a2e144c46e88cd11a903f6090811d0f8e11ac12287010b0e04442c587790eaa15bc3c387670e1a194c21980790b6a16dc1b38001077a233a07cc121023a02d406487c71042046c192830b01f203d41848307111e22d4462868d1a22236446d846b098a000c4bc8890816b05ac2c58349016a2a54061c6630e5a49aa05ac11f02d6215c1368a9709aa0a842b4811d11ae04843fd811b128e0d140888349048a11ac38c80c3016a005c17082e501b6037c52389d715a219e40008003131e04b444f9241031902d608f885702421fec08d8947023a) (ReplayFast.packedGroup 6 0x24369811b02421f341e280750a4214741cc88f901be01dc36380f905ca038c03c42e5823e047441381210f9a00144748355057b0d6c67140e381be047400488d7078a0b7405a85e901c61c5207cc0770d8e046c08e86d301be002444380f31831038e95b86d080ef047408d8009110e04843e6807711ee038c02488bd0c7a3432071c009023a01dc47b83c500ea147447c811b0da614841cc856111ae0b7437e8017110e0c0408f882702421f340888d110ebe0a843a9832f0e1e1ccc03c81050002001404f88e911fa0dd44644077823a00241e280750a3a23e408d86d30a420e642b088d705ba1bf400b88870602047c41381210f9a04440258d110ebe0a843a9870f0ed201e403b8001000a008c474847511920f041b3843080eb0f1403a80df8d5615e419b811b023a1b4c1e2800911ae1ac4379888e80eb047400488d705ba1bf400b811b110e0c0408f88270da602d42f481110daa1e9c3d4873f05420a643af88c31a22223c2a58779099e341200bc11d0012235c08d88870602047c41381210f9a1b4c05a85e902220d242b6856708ca11ac22f83990ece23dc3028601078a22c400b86d50f521cfc14e82a111361d7c2eb8c7317c9005e36985790236047419b86ab0d62223c31886f480131b4c05a85e90242046c00b8cd9018e1f6c06f80e300120c8c15e82ff0e2e1d7c26a80f9078a33743ac87a30f4a1ea4391870f05ca02e421980b701b2117c485807485cb1b4c00b80c7023604843ed8cd901be038c0048323016a17a415e80f919ba0f143ac87a7120625543d2842305fe24ac17e89350002000c48a8ae50b6a1764483876681f31b4c00b8cd9018e037c07180090e2e1d7c26a811b023a0c0c44782ff12560bf449a82bb02421f6c16d80b50bd215e4088858b01f21d9c23582e5069618344ac80270a460cb43c380590ec61de403b83ed084a011c1e0895f0c7a1152196c12102361f6c2358579066e33f434642e588d600940e1873b0e7201643bf807b0caa000400185b515ca245207cc579066e2b1a071c12102361b4c00b80c70fb602d408e87010dfa1d9c4ba86010c06256402280271631037e090811b0da6005c06387db016a15e408e8337047a08ec122834b12561d9c30180df01c318cc38840df8242046c3698017018e1f6c1228767016a047411e834b0c0a25640138603078a17fc11d892b0d8e03e45c785050c5e1642004c11b0da6005c06382db19b2044408e80090aca133c26a89670ebe34443d8888f0e7e1cdc3388ccc8013046c3698017018e336408e80df05420a643af89311a22223c33986c7199a002468a876681bf048408d86d3002e031c3ed82db19b202d42f48587022204742c587530e7e1d3c197876108461ea490f8a611206255406f879701c2038c3ab8cdd0a46037428f83990172259c300800106b61d9c1df85b51005038e3698017018e046c48a895502421f6c16d80b50bd2162c1a4856101c619443b385d90cca0b941e286d501f218c43198a1512bd0b96090811b0da6005c06387db19b202d42f4811d0c0618041a58959004a1c6c5a583ee81c71584023811b0da6005c06381210fb602d42f48579023a162c19b8619085e257c22a845707820dd41bb896b0a8a223c37a86c90c0e256401383ec81c3044400b82db0e9e037c39f87a90ea6108c387812102361b4c06387db016a17a42bc811d066e038403b8561004a009c1a583990c1a18141e287670daa1a3435580f90c321bd206fc12102361b4c00b80c70fb60b6c05a85e9023a119423583990ece180430283c50696009407140178da602d4090811b022204741a4811f128e215c3fd80df05ca0cb43af86ff09aa166c63c85eb111e0c2c00b8a950d4216d43d98a8518e616423d9c1110da6046c4a381210ff6047c42b832d0ebe1bfc26a82e501be047405a8c790bd6223c1858017152a152c2f4845f0096038411e89d70c060f142928779177d03863a987570e1e038403b472f8a4a1b5a350c6ff0bd21e343508a990f36180c39f823d13ad0cb63698b1b05ca037c09087fb023e215c08d8947016a17a4088811d18f217ac44786fb065a2a5412280170e7e159426787a915161b5c3388a98865b046c08e86d3016a31e42f587b3111d0b9606f81210ff6047c42b811b128e1b4c05a85e90222047419682a105321d7c5238d11111e152c3398675078a2a2c29284cf011e1b5c39787a7004a009c3bc89d7073211ac3028a9481bf1b4c05a832706520b9406f82e101b60ba44eb8a471532180c54a88c102421fec235811f10ae2b4426784d5151619d43af48c193ae291c09087fb023e215c1a283490002000c002898f14f6227e09685cd031921de36b8465126d200e122846b16111eb608e81210f9a235c36980b5047a091445686030ecd1dce30086ae8edb11ac3d6890680e7046c08e86d3016a31e4401849b019217ac447853f0df604843e98519104204443388673128624bc267808f053201ca24dc6d31006208405a8c790bd2048408d8111023a1f1c43d85eb0a82223c37d87730ce219cc46a88c10a26133c14c809100e72fcc27e84fb17b2126c329876d24ae2d54394877100e602e23b9c11b023a21ec185854102421f1c4108587068a047c1ce86af0a2e1b3c3ce87a50f56108c37586190d5216d448388d90bae17543b988909007)) (q (ReplayFast.packedGroup 6 0x2402c80cd0222005c37f80cb02421f0408f881d054201dc1a58071111e135405a85e90af20cdc039888d0193180c4448cfd0d1101de16c823d0e7d01ce00b86d300120164065811b023e0474066881d0542135409087c10dfe02d42f4811105ba1b5439f87a7048a08f43bc888906961194302887e80e3005c369800900b2032c08d811f023a033440e82a109aa04843e086ff016a17a408886bb0a7e0c0c038888d0a2e0b7436a87a70f521de439f846508d608f443f88890c0a0d2a038c0590606002429f86bb002e1b4c065811b023e0474066881d054204843e086ff016a17a42c381110b1601c428a851310fe220c300860d11120d2c12282d910061cfc2da85b70f6a21f437586e906b6186c34783b911020dd44424071816a1b4c00480590196033403783030a7e1aec00b811b023e047440e84d50dfe04443aa87ab188101be08e812102361f04232846b10fe18044444059802e1bfc00486d3016a17a4090811b0222047441084d5054231e403780c90a321f4c2f5888f0a7e0164002846900e601c43bc8329047a1e9c36b834b0c060e7202cc0090236047436980b518f201bc06485eb111e14fc09087d30a32005c41084d50dfe044402c84650ad1016600486d300de032408d893d023a02d42cd8c790bd6223c29f8519002e208415084d50dfe17a42c3858b069224fc02c807706a201c4300839d0f1a16d41dc922b0cc901c608d81210fa604444a48cf108d601c203bc11b023a1b4c05a8c79001201bc06485eb111e04843e98519002e208415084d5068a0cfc1a4833700ee250c1ad8ce309fa1abc665860d0ca60d2c0128b6e80ef023c05c849d24ae1c8202cc11b127e24f409087d309aa1bfc2c3858b0002000c488835500b2037c1df879106b6495c4a1808f093901be05a8c790da600244108121023a1f1c0378005119e01dc28a851309e223441aa82bd11a901de00486d30236047443d81210f8e208405a8c790bd6223c1858541002e0a8426a86ff022201dc06f87990f361de439f846508d6234446c86050c0222c206fc4d50abd01de08e81210f8e1b4c004882100de001446780031122091411d88d9116a176406f406f8236047436980b518f217ac447800910f6150409087c7002e208415084d50dfe17a408880e301f223640378329047a228c302860311a221dc1ce406f823a044441081210f8e046c43d854101f22364185806f08ca01dc3b988d081f30914235806e81c71b4c05a8c79001213c42768d3e81bf02d41a28349000206340c5859f02861642037c06f016f15bc386807880ef048408e87c70bd204442b3846511a2181430088b1073a1cfc3d486d480eb16e44834059823604843e981110b6a176402c4073800a11a4038c4330add01663b68948802f01c400486d3002e032408d80cb1296146405a85e9023a162c1a48c790bd601cc447839d0a7e1abc17486d70f3a1eac02c832519e21bac2eb86190cc9016600b86d30012032c064811b129601cc1ce82e90a3202d42f486d70f4a108c03881210fa6161c1a286a90b6a175c02c8655129101c600486d3002e032408d80cb1296047c41781210fa6146405a85e912220a740018073073a0ba436b87a30e461d0c3bd89430cea24bc046826a80b311ac23489490baa24f200bc0090da6126c08d811d11b6033444540098da6161c1a28121023a002446b87cd002e0904122889b0ece01643af85d70d51016605a8009002e1b4c08e88d702421f34122876700b2090444d823b117a0cac08d8887023e209c1a2833709aa01c405b809d2506232a038c009002e1eb41e2811d02421f3411e88ad016a1b4c46b82450ece18144798521065217a439092b701be1b52037c0f301f6266c05b4059823a04843e68241113608ec45e823d115a047c41383450b160d24000800500e201bc47485d9031a062c33281e3044e2d4a00bc11b023a0024443811f104e04843e688d70da60d141a4807500b203cc03b832705b20b5c45688c30ce61d7c26a8017016e000400180051136227c4744017816a0474004807500b2011c08d888702421f3402488bd009623dc17288d700ee0b5c46186730ebe1b4c16c88ad0c061d9c44780f901f6005c18085e90e3e1c943d58423053219542dc87ea80ef046c08e86d3016a002403a8059008e221c09087cd009222f402588f705ca223c37d80f311ae0c0408f88270222038c191875f00ee499c39180b7099e19c447c432389aa0a8494442e58af2162c31e8cbb08aa181c1e940e381f20474004811b110e04843e68059009222f436980fb008e01d446b8301023e209c05a8579068a04441a480010006001444d88e901c61d7c37f82a10e9a1eac14c888f197617345e3818c853304741a483370dd21bac34886191196050411840f9823a002408d86d301f2235a02cc11d0012235c369811b00b203e635585eb0d72223a02cc11f023a002441381210f9a0164001889b000a23a400080b50b0e0d142c583490b9a0ef40c5818d0b622f1a071c11f023a002441380b518f219cc33888c30fee23e202cc075002e047400488d70236221c18081210f9a02d4088807900b2038c3af80770ce631e44618b2505ae0cba071c11d024200243e680170236221c08f88270b0e15e4262809f097e23f203bc11f023a002441382990ce6230a03ac017023a) (q (ReplayFast.packedGroup 6 0x3d823a2c49504d91a263359182894f111c22284390b3616842ca8511094e4612288c2cb05a6488c0d1805d007600fc1e689e8894f197c8c48cff1a063fbc7c1918d092a192c38283cd0a1214442bd854b0d1214b429583b915862bcc47d8af7155a118425684a7126e0dd239cc5a10d7219ac39c87451fc619ac33683d10e8a1d4c3aa83d70b3616843afd10922c606cc35887598bee16ec09347558b4216548ae475387a20f5439b85a122d51d161e883d70cd6165456489cf1f311ce62d087390cd63f8c3a1c41714251cf61c8873b82ce277a39cc7390906278239cc4170cd6284c2ca86b7200d0d7e1c1835e8e6f140c38d46b98d7242342ca85a1213e420439ac389057b1c9415e473387ae0d52392c41706dd1c8691490728e370b4c911821f0346043401c80628d731ae438bc66b21251c461e685010eb91c161e986eb87ae0d6235cc5a10cd619b484485950d723ed232ac07d0caa47d235cc4b10d620dcc1c58389082e36dc85683d523ea01f4281865580c60c6e18d810c8bff17fc32a85a11ddd19562ff85a10d8117fe2ff86b91df616542cd8f0b0caa2b2236bc4f9091117fe2d086c70b2a1ae477d8f0b071217fc20b82bd857a0d52369c38914dd1ae62ca86b88da3125435b46c79dde1b063358ef48d770e240938ac90bdf17bc2e046b98cd61ae477f46a18d420dca35cc66b1e2e1adc24a8ea68d6f0e241ab46b189620dc2290c58f043a1484357c28b02a11a8620b869787aa13ac2444693843a054201dd27f007614b41e940c1817a0304348c4e700391a360e98caa8d1315c42bd84bc8a6f00f4020853724fd07260e481a28ceb0d3c937858709791026204858c8ce70fd42c6843507a119c61ef89da8cab3c341ef8f008ca311b4205463f87aa0f442a685290a1118f621e83f48c670bcc0f346318c2a21bc020462f836604aa304c1b3135d181e22186f28c070f442a785088c0315f422b456d859a15b22ffd1f91e1517f61ef89f08be30f7c29a45ed834617b4940840b008517b60d19281008611e401e45218b1e16dc10e84cf02a20694186834e87eb0fd429045eb87ea0f44239803f0ea201022ebc30d061e48e22eac58f0c7e17f436145cf8aa6042a2e6c24b0111052e13d814a8b6f08744de456d858e15b4107834e8adb0b1c0d081c9069d15ae15b85048ad305e400f4567887e0f5464383d08acb07fc6194563857e474a2b0c1ff1dc1157e56582628a97149c29783d28a8b10dc1fa83d08a8307c45fd453f834e290229ec41706450eae1d5837e8a6b13e41e4453186d20f2a28cc5191dc1148e15b81f103490b2e0e982ca8a430ff42c6451983663c3228bc62907a9145620b8a928a1f0f5c1e9450d81ae069c02144f187ae13561c18354899f072410981a0898b2a7c09342a18b460a82064c2a501911276380876c89370464401447582321a22126c24d0b9d0e6e089839a8533167c14c40fb8a5e03ea232c5ad0c8510ce2d285f085bb0b742b543a1873e0e82218c4d30f41037e23680de884b0fe462a43ef843223d21e2cc990bd90e764c8923881c31674070439988d61a321bac52516f906262d18bb8830f06241a18186865f0a9c060432d938627d2195c54d0e690ca60db8196864f14943ac4325862e3272191c5a916190c7e2cf9218821f0c7c08743218b620dfa185c59d0d2d0c0615a86b685db0c4c36042e58a6a1c1216cc5a506c10b5e34985c2857b0f5c1e842a184ea48dc15b8b168533074409a426d872e0d5a135c2b10181070e1ef8ac881f7128c07cc5830829038e17c85310dc503861fc876a81bf11bc54140cb858e31a2064c315051d02d628785710a1901de1768335059a079203ac4b906e101ce123822880e33bf478a841f1e0501be3a2871e80b3163c1f8836108de0f4200bc579066e169c37b40098af2046c08e8337016a17a4369800900b2032c0668071111e01cc03785610ac614f44408017111a0b7436a87a508461c4408e812102361f0430c86310d1a222200bc11b023a1b4c038888f0012016406680cb016a01cc037853d110201d427a85630ac2005c08f881d054204843e086ff0bd20444303859110fe18241a5804500520fb40d1876516d20aec03b40758af20cdc31b86f680e71aac2f5406f823604743698071111e005c00480590196047c066881d09aa04843e086ff016a17a42bc8111066e01cc19082ff10ea037c037888d0daa1e9c3bc846b01c22222037c0b5002e1bfc369800900b2032c066811b023e047440e84d500e60c84038888f05fa21e417f887501be038c39e82bb064a04843e085e90af2044419b806f0eea108c03a887f01f203241a540f98052070a03ac06f0bd2046c08e86010c1a01d444440df8236047428b8513111a220c1368639119901d608e812102361f041a4833700ea194443886190282068c1154073823604743698071111e005c00480590196047c066881d09aa04843e086ff016a17a42bc833700e61e2406f834b05b208f407185670a2e1454446887f0c02222467e865081c71ea42f4811b022204742b786d500de223206fc11d0242046c3e0811101be15bc232846b10fe181444440df8236047406f4073802e1b4c00480590196046c08f811d019a207415081210f821bfc05a811100ee0d2c03980df8a2e1454446860d10fd01ce369811d0236) (ReplayFast.packedGroup 6 0x42048a78ccf1fb61ec4866852122a610b436941698b46165405c816903f31cd484f41698b460d9c10b85950172181c39a91ab20a63fe47c68d2b1a4e10b415e882f12160e2c133826903e2082410581f902d2190660e81a08c0f168c1b382170b36165405c8545099e200c93587350b2a163c8298ff921ce0af40798383071637c43fd81f1034a488c3218641059a181a417c12b0a7e242a413c5a3211120861eb8ac89007133c2ca85a30b1e148410e811f0242161c3a0818c8ff704ec3fbc0510ebf054c035801c8bd706cc4c140b98b42168c2cd85950bd619ac05c908922ba3f8c3af857714251f6e0d98a348f8f10b465145eb8cd602e42cd91630cda19ac05c83670b461f1c10b807f0fb627a428185010bd6115c1e883d70ef2069c16985a3211204ac13285fb0fd7098c3668aa88fb73f948b487d389621f3621683728f8f19b433580b90f8e488c10e90d50b2a168c84487b122b91f1e2ca85a32116457c67185210f62435a3dac3fd07a614b402147b38b2a166c8ac47b182b6049c29f8c328f5b07c44da45fd8bfa0f523d4c25503191e0607987808f4f105c3c040b98b4602e23cec07d00311e461ac857706e502e605c83d1082e16543c8836f07121e5e33590068f2302e43a183d08e5319ac79c40b987ae16541b3805f06aa0e2405c89cf1e5502e61c4838507160e1c2588359092a12445f18bdf1e6a03cc1b9842b0ade029c055872901711e1e05380ab01730a5405c478180ae271c05547558b1e29ca39cc15b14dd1a36414868b8b1e086c4c6868a8bff0e246db45fd991e088c3c08068831b05340a882a5031917be26a801a86db010401f82f700750d7603e83d30e721d7202fc5ff00fe085c02f85950b42166c1ae916d1bbe44dc8ba8add22ed0d761ae836d0bde17f47b78f7d15ba3dfa2fec5fd1fae1d147f545fd815e17f40b387451392002c89d81a7036601ac29b868d21f917f689c89d522fd17be6e88d8d13aa37821b6cf791bba44d43a2916e86bb3d046d8907d0e8a423a02fc07f06ba16542d0859b00bd085e2ff807f06da0d7410b85950b42166c2f787550f0e17f40b387911ee61aec7c747918722059c39e801116ca3f6a3c3cb111baa27f46f947559f0a1e1c6f345efa12e36d484f908121420e444fe42178bfe01fc1b6835d0b2a16842cd82170f221d543cb85ef07161e344fe8f2c8bdf3e8c7ee8fdf02ce0e4429a85ef13911e5e6c28d9913aa367a3aac5950b42166c3c887970eaa1e747ba87a187221ac23cec38b0d611d563c6873d0cd61d523cbc4b10b4216543cb8d931b161e6e1c483708f2f12c42cd85a10f2e19ac6ed4797892a1b5c4ea8da88f231e446cd8f271fe63f641c887728f231e443cb8f871ee23e243ccc1670d751e5e3c6873d22891e466c78de90da2374a10bc791042e365c7d78fa915ba3ec210bc2171b0e3d1c79f8add1e91085e25887970f1a085a3cbcdaf13aa36e23c8cf431b661e3483f435f89621b5c245853506e20f5c1af478d87161dce24a835686bb19542b885750ae61d7435c835d0772164c20546b980fa1ae21b6c07f082e0db42ca85a10b36017c3b9878d0f2214442fed14f0bfa46a23c8cf850f0f1e1c7f8478d9bce37c46ea81c31be51e260d387788f0f1cf48c8477985a6068a3b9cdb506de0e2c1c890810b2e427a1b6c59b082e01fc2ca85a100be0db450987251fba14461c8836e86db0db46cf8d991b0a27546cd436d896214442538da31b4e0e241b645119bd247e46e944a789f20f2a10bca2f2105017e03e805f042e01842ae810d06620cd40f38536842f01f4328846d081615ec25383b9044e085c1a38a870039017e288855d021a0c4402f81a48d730d1c135c26b0039194603e8a9b08b1144603e80610446129c328875c894f15c42be844e80ff1ae4253807f1ef63fa42888c4b07aa44dc39b8ddf015e16548ba839702ce0042288c6b9094e01fc2c78445088e45e4288910b0b2a166c8ba9177036627bc9018ddf21b201f44d7828b051a043403081410ed3030400c451180fe129c2888711a2fa1c16334917a80ff129c35c870500fe312c54983d507a20f5c39b85950e22454488087539baa27bc8a7471193e22c441aa407f8e0a129c35c841700fe16847ed86d386e612e48aa4633836637ca03fc59500fe105c319871107a60f5c5648ff906e612e48d64633a3f21c946f8407f8b36165403f83d307ae2b2488e9053235e46a42e8c1b3140501fe2cd8417088e16543b484450b1e0f3428487530a9614b4295807d00ba01fc0218633034e1a042e8814d0da647e490190e68da7447c85e8dcb223a05643694769a3f246aa392c38b06dd1c1625386b90e4a1da462583d507a21c141fe85090aa603b40348063219a07c403e8dd50edb056409d47698e4a129c2d085110ecf455c33491548e4b129c39283d10e0a0f5c2ca8ac90ec51d960ad81671b811c96253876507121c923b2c5950a221d8e8d7866923591d4e1e685090e7314b401f44a78b421ce425386888e6f01f432a855300c51a26335913e894f1ce4253866d07a20ff41ea86890e6e140c32a866b1f021d146f147378a121cdc2a984528e6f3e0c3a28de48e0b0f4439b83d48d13165434444a78cda1ce435c866b094e463c2ca86890e0a166c8c347058ea6378c3888705092a3e023a9c74513de)))) (q (q (ReplayFast.packedGroup 6 0x354485874905fe0b023d3c0f30b1e0d541ac838309061e9c1be49c380fe26ee3358f80937316543358f989337069c50b47a9889a089c4d9899b0f5201924cdc44d044e26cc032801506f926460f8864c931f105c02b498d8b1e276a31ec3d50c7a0f4a4bcc44110e125de2208c2b14ad25ce53886c4864b1c4c11389f5089a0c94034493f87aa24fc1e84971889a323c389822300d20c4464e44ad895a1d5a4afc43f0ace0f442c089558b162e7c20a45fd888e17f24a4c59521b5250e2c7843f0ace0e04353c5790b0e12fa340c6a70d0124fe1e687f90c5248ba48acacf08822932488c58f0a962b4c2514907872202bc0b08010919b15ec2c1840b0eb912d60b0813a80ff168c03f42178b363d2203fc4b500fe085c43ec59b1ff5085e03f84b512aa166c25a807f042e0d4443e85b5127d085e2cd8f2c80ff12d4466875f119a01fc25a89350712166c25a836706aa0f841b782171cfd233603f84b5119a2364335835f0b36458a46cc5a11291233644d807f096a1ecc25888cd0dae1254498407f896a01fc49e84b500fe236449586d10b42236e2cd914691b301fc48a84b5896a236c481890703862362483c4b511f2236e25a88d911b60d9c27c898100be168448389d511d238fa483ce1d11d30f9429a48db896a406479889430da2222a46cc4b500fe236484b8f430da2168483f48d9896a01fc48848d78cc21e7c12c8257003912d62d084b48e1b094c33045bd80f61c342b744b5896a16f447488b58cd63f8a35dc15b024d16f62de83df0d7617c456488dc8d7716f47d289d51e4916f603f8ff11e4e12542ca86b71fe5085e2108216896b12d42de858f0d76234c88081b3024e065c0a9815b03e2053486646bb8d7612d42de8367116a14d425383e5084219ac02f8e68916b163c81781b30b2a40fc093819702a6056c0f8814d20491aee25a807f12ed12d648385bd00fe257c88a8971209a341c6858f8503660e2409583550d760a5c13483e907ce0dc40cc8163096a12a415d87568b7b25cc2f48979116a234c81e87b1219a1a342de8eee916b25e44b983670962235c45a84f91302284c02f841f0bd214d43d883e511b6393245ac66b1169235e1b3881900be235c1f2853511b1260621083ca92f325cc483c36707be241c4bc835507120f1c464842123ca017c46249799592232a483c3df0a6a1ac41c489d5120d25ce03f897312ef450c4bac66b229525ce2f4807f06ce257c4b88389110a39d410b87b115f625624b8c07f11ed257e44d866b0b2a01fc8cf4959a32a342429090de85a30b440d249558b42253e2cd8fde929b166c868494b8b3644124a4c59b2081251e38086ff0b7d25160d28069056e48023d9c5a10f651b2e2cd91168b7b163c21080f3078e014c02b83d700d607c40d081a5137a05440a6824f03de0a942de803e8b9f1084485410f8b9e48b408786ca8b6f163c4dd86608a4314842db49438b46165480d49118b46244249fc59b127d25064f98536927f1654801493d8b36464a49ac59b0b2a46a2498c59b0b2a3e5a497c59b209d24ae2cd8f88922b16542cd919a9223165484c49078b2a3cd247bc5952321222e2d1888a90df166c437488b8b424052437c5a12109139e07980cf056e03440d284eb10dd01fe03f888b09ce23dc48188f910f224162d1859b2141240e2d185a1210124062d1907291f3168c2ca909e91ef168c72148f58b363e3a468c153015a2342479c1b102551d7e2cd85a122a1139e44584e70ebe23a62d08fda91bb16547fc48d5a1d21a3478644e78ebe23542d0888b11a616d41b3859b1ee640f48a880d9037e1cf4019802d024e37541eb806b02a60f4400e801908de139c1dc48d58ebe222c03f88d48abb157408648db8d1a16dc70a48d98b2a40fa46bc5950b42399246ac5a11cc5234e2ca85a1229d23461c1801e8ebf1cd4445807f0ebe2312466c5950b364172465c59520a523262ca8f8c918b165473e475f911616542cd875f20a646a406c88c387d606fc019475f8b3616547cb83eb037e1d7c1aa48ad8b42168c7d4488b915a222c33585a11fc522b62ca88ac9183056c64148b1836e478a456c5a10b46222c456866b1162422444585a10b3612c41b984170d620f441eb9163117b06fc3ac48b58b424112458c5a122b922b62d0888b00fe227e3358e68911f19ac797488b8b2a222c447889f092a1adc2cd900311470fac1ac489f8e6a3caa447c4b1111e1e4624a8790911f223c44dc3890d6122462cd8f36911f168c2cd8f471f2e0fac0df86b10ebf0e0c1c58d9300621d7c093488b80fe222c70d86d11c59222e445888d892a15de509857706b1222e03f87351c3d16de2c785b6910b0fac1aa488384a649aa43ecfdf0da2400a43dc981190521e61f58ac890ef43040df8e4a8b6f08742db81a1029a093c0f7407f8b4201fa43ac4df09c60d1a438c73707a9143e06a80cf09d6143c66246078c0e0142437c3d5105f07c420b890a900720bc079841702560f540d384eb03461fee15b80d48da710b431ac2091215181e03580d70c69082e0f89223214d05a63da850881732ac4911407f81720d9c2c785a30b2a166c10b807f02d2082c840910122a206cc093819702a607c40a68a7c841707e42c78735223a46a40d98197024e28d40f88153029a439a0b4c5a306ce085c2ca80b902d2) (ReplayFast.packedGroup 6 0x1a0481487b111951a06618839d03e2159c82b858f14ae105c465926305f919ce13282628adb163c52b843d0bee17cc0d386cd03461ed412f856d0d0219ca36dc03b00fe25c48b686db095a0f7c4c8869f0366442a4c8c07f0db6048c4c887b121b1264603f8ceb095a166c1ef85210f5e0f1a4b8c07f007641247bd858f0eb2442c4b881b30bd628d486c497180fe12b243dc1b110f52566020804300d6035c02983c301a10cbe39c904c828301f411289590282007400c83a9065d256603e91f500c2112c086473b872e1cea4a4c2031215200e1cb89de8eb3200c3ac809309cd24c603e8536925f080c0cd492b81e6068c0d082b703e2035448583c3131924560f8805091ab053c0a6827b132122f61f588bd110919e678089431e1d193601d807f0b1e24d436d864d0ce223da326c07f00761b6c2c787390f0203cc3268209015612941c0843f0cf12246448868d12e243aa448ced517621484787486d92b244523d7c42722f11e062ca8f0a8db716548ba46cb882e498a33cc595235503960d381b11cfe1ae403e8459074e0392328c5bd0b3623521c9c393092e0d5a2dec59b223d12b62cd917685fb166c82a42c58b36464c39c8f0c852b0f7c4c642878ab2018a01dc59b0075085e32884590eba01f42b8803f00c20bdc086833503cd01be0fe8c32807700ec335806f042e19e427c807f0b1e1b5c25283cb082e0e048c34217807619ac24a8f9a83e7109c485406f8b4601ba080c06b01ae00fa037c4ad00de040401d866b0b36468a080c03b0cd6166c39c8f1a80df12b410b806f0076163c2de892f01e61b2c1ab838306fa0dfc20b84a500ae1e040fe859b21c101be256806f0b3600ec0f98f4880df12b42c7810100761254498866b0906121444880f301aa034405580a7056e09ec17e829504c60994094815b02ce1dec0378286842f085c256803b0db619b449582c5125d1b6e10b85bd8076125449542178b7a166c10b803b0eb2407210bc03b092a085a2dec5bd0b361d6433cc03b0cd641822dec59b092a12b401d858f12623cdc5f38a57082e1ec44858f5703e20e72256c03b0cd6166c03f9186807716f401d429b8cd640aa072c86d007902ce335901e8077168c335803b213600ec256866b0b2a02cc8cf911b03661aec87140b3807619ac84d80e5007612b43358595233e163c0598f07092a0a6c3d4866d0bd20d443a2911b0366228c4d782611cf2469c5548ded0db623343ae923b0d7112b605984ad0b7b275407244ad8b4600ec33585bd0959157e09582650abd16f601d8595233e1ec484d44ada1c61a34783429b80fe017c4518e6a816700ec072858f053612b44ea80b30b4619e2059c0e513aa1254451803b0b1e03cc1ac835707d20f9c1c1837d06fe105c252890b00a61224053806b023208ec27980ad015e02cc00d8b3b0b7919e680b90310bd606cc51a9026895b0a6c335866d01ca275424a803b20a20b162c780f306ae0e0c1be837f082e12944858053014e07c403580ad015e488c00d8dee853700ec072807f0cd627548b9403b8b4600ec07281f3892a163c080c35906ae0f5c1c183d306fe13ac8e840ff8cd640da01dc0e5092a00ec02f866b00fe228c739403b8cd601fc849803b01fe0404072849500fe06cc1ac921702560d5c1eb83e907ce09a413383d3146a065c275894918fe07cc1008489072612b2080c07f222103fe03f858f0bd6444201dc5a301ca125407f8759122a1ce41a889110bd2163c2ca89430cd619b414d8f1f0202192c162877905a6488c08782470cce08c454689690662031c01d8cb6858b1ce476887b11db100ee01d88fa853719ac4a1859501ca1ce41a88911092a17a42db8f1f0202192c14d877905a6043c5468969019a031c57a88fb0a021d4214dc66d0cd61ce479141018b2a3c5a07fc9150e7203fc3358eba81ff24544a187390b1e03fc335866d1372418c32581010ef20b4c91182470462229454082630cf21b12080cc43053640b207fc0e5092a24544a185950e720d44488818f0bd216dc335866d1372418c325906505a6488c0878a8d03e225a408080ff058a1d2c3d786e98dd218924dcc59520bd24562d180e5092a01fc335904b0eb2017c03f8595122a26e44e187b1114639024e1c8a31c9d26e64518e6e922b01fc3468efe8eb303cc1ac83d707a60f44275841701aa148e291890a8e73163c4bb40e58b460392395c2710025181e0798a3503fa181c068469f8eb20d52072c0e507be26344e1463d919a1ae22a3c1b314a50c0e0d986ba8537295c10484170c4d06f60df85f6837301f401f40e581ca06d63358f4c835b18f428185010ce5040e0ff864b240619ac33681ad036a498c31291d30276151c18186e902be4952072c9c301ca040c3358f8a820717a41a8895f02061cac3d3410386a217a44af89b902b6040c335864b02b6049c09487390b7e30cc0d981bd03720e4c37f829b0d3e081c5e78ad48207040c7b547a78b1e2f347a88f590366294c48a8e9e8e57163c2f5866b1ed903964e189b90b1e03947a18bcb128625dc52b8f4b1d3a105c9318bcb03e208241ce8f3a85c3163c4a1897717d63d647528a57105e0e72072c9b90f62270c394866b1f1619ac2c789771d4e19b4335818f1006139c17080e50f4e3d6a072c0f307ae0fac1f483d307a2039427584170e56)) (q (ReplayFast.packedGroup 6 0x34e45008e8304ea25fc32840f986ba16c41c985190a4217a401d835105fa09d409a81a714a63b542208acf07aa0f5c281850106aa28741c18dc106f621c407c45219f5a429417090688a33192c1ae85b1072600ec3268681217a3f3c819852104ea0f4409a83d70a311a062d8867985a619e491140f981f212fa33cc5e70cc3032491b465187d617da326cfad20e6429483486418f5a488a312d1b90cd246da303c1a7033117ce87782750bce256c0a98df9072e17022f6d0590cd2416a2ded0a50cd2429a2dbd1230adb19a48924521882e110431a8ee087cf3e543348f9287270e4c1f386710b6216b429090eb06db46dc1b68ffc8a43192c1ef803b04ea04d428cc1a70bed13c634c848b0d0512b614285f7145604f21f4c1710bcd0f9e1c983df1f5a0f9c2d685b1214641a4852864b0cd2429c17085f70f1241ca1f3c6710727425c1ae85b121be465c7f8836d850a179c0a9813c86bb00ec2c842fd83fe480c0d3819502610b860ff89b480bf109c4a4403b80fe017c01d8fe9058b19ac7f641d387ae0d7202fc05f0076223c794405f80be00ec0b4cfa5018f19ac7d3405f818e017c2cd803b0cd64022063c05f007621f202fc05f02d200ec3358595200d017e162894302d200ec170805f018e0d442f481d3024616d44a189110e72125401d858f0c9619ac33682ef05fa0db41ea8381127e0f4431f850112a90db601d81d30b6a1ce432582ef05fa17a420b843d086a042c32f89690c9600ec2c7835907ce0fa42f5862307262fe41cd42fd8bd208b47dc81b3040627143868a3085df056c600405f858a250c0b4803b00be031e335900c80bf074c3d883510bd216d41628943122205a424a803b0b1e192c335866d05de16dc02f896905fa047460c88fb05a6031c54642fd94ae1a041ce42ef80763f12170c2c50e7205a401d866b1d610b160b485f100760a563358ff682d300ec46e829506a224440e9803b180e159c7fe864b0e723ab445e8e2b02d2151c7e74169980e1ec40b48fbe852b00ec14a8ff083a7074c33585a300763ed20e9c03b0b463eb20a0cc8b0ace43aa02fc7390b1e046c52b839d087a2e8a01dc5a300fe050402f803b211905060a082c500be00ec2d1901905c231642c7909706da295c2b384170c6a428a0a0c05f007601fc0a081d300be00ec48241d383a6168c02f803b052a425c1b681fd20320ca44858e43082e32fc303422f83fa242a073c2ef01cd074e0e982fd045d10263aa8557097d100e330879f04b205d400e432f884e498a117c05f007608bc16281d300be00ec19785a306db425c39c8ec6865f168c01d805f120a17a447c818f06a2316484b895f127e428c20b820324c50b1616281d305fb00ec02f82e1852a2412162c5a30076017c48285e9045e240447c81d30b1e316484b852114ae0e7434090a2845f168c83441d380be00ec03f81418b464232072c4030811017e01d82e103a6017c2c782c501ca050414a85bd126a23d439d815b0d76276c64181a707ae1e9c22c859b1be505062cd836c81cb0b140e9803b05c2017c1e083510b1e0bf411787590ca224d447a873b01ca21ec3d340e58b36163c6f988cd028203944d742fd8b1e3b8476a859b0bd63c32162c1d300760b8402f858f058a1ec43388934858b063c02f83c102460d4432885e907be165444882c50d1a439c32585f7034e06fc1978e50858b3b545d88781073a192c0f885f70be618940d386ad0ef23c4a117c1d307be00ec170898d00bf048c03f805f20923dec73691e50959074e17e803b05c20b142f481d3045e0db439c9115060623da1b6c7810a321aea117c22f0f6223da197c58f034606842f682c70af615f429b807d00ba0efc1be422f858a163c39c8bb10f0219e452b815b0c96105c31381f10c81074e01d82fd05c20b142c781d3045e3c0488a88f721be06cc4d789ef1bce050434f83eb1ce908be2f4858f0e723b8476a87810a3226bc4e4828d1afe1a7c1eb822f07d6383a117c3510bd2048c4af87390b1e0db4042822f182e05320e9c2c50bd2048c44881d31e02342434590de83a71ce476a8bb10d961e020b4c93f087a0e7410782190ada0f5c1e98169034e074c0ce812b069e0994145826282d31de40b442fd80760b8417e812300fe017c7bd8e6d01b200ec03f82e10246017c73688c309590bf603f9049065e3ad2170c6db09e20a5417082fd01e600ec2c785bd131a0f843d3864d034e260c51a87588f4f166c73f464d87ae2562278c2e100761e9c43684f1127a1f6c88a450f8366065a278c2fd0db6163c287815b0c9a04e4485841706fa13c41e8486d8f4e0b8401d858f10da24f488a85eb21bd21b617082fd01e61b6c01d858f0a1e054c46a90bd0b36250c874854721d5143e17e80f30db6163c09482650a1e0adc131827b014a02ac55f8b648f4f0b8436d803b0b1e23d44648f851eca06cc2f586bb12861e9a170c2fd01e61b6c01d858f05c20a544958935034e1ec4093815311aa1d662cd90e885c30bf401d82e10f6223243ac88f685c3063c17e80f30db6048c01d858f05c21d6449e8d0921be23dc2cd839d11aa21b40f881531216262c53742e185fa1b6c01d88f511923d4c7c28bdb05c21b2e1ce893f0d0307c436542fd8db600ec61888cb209a159c34090572066151c17e48cb80761b6c14a82fc8d03) (q (ReplayFast.packedGroup 6 0x25cc1ae88f5225e0e4c7b6497386ba19ac2d685b10b5219b401d897321f647248e181ff05fa30cc85b497381f219ac2d685b10b52260c4b98393892a00ec36c86eb0b5216b430b860f04a627fc63983930cc925ce7ce89731eb5260e01d90f3238a46f40ff82fd12ff30cc85849798362480a4b9d1d324060adc0d387e692e3480c1ac81a707ae185a4b4c57d0eb905ae0f1816a81130954044495f8aae1bc23f3c6d918f21b143f38959866a22ca4aac275063d250e23e83be927f068410887e6927b1b6445248bd8cfe288445e493583ae141432983ff0d7e185a3dac03b0f6924ae0fe8f0e8f6b24043da4911989e0692452c6850cfe152c45247a98dc2183a32bc7a90cae1192480c1411856240234cc6d90d3231e2482c6d90d0924060a081d1066e0d2411881a0919315e42c384bf1579230e0e68c68917b138435447b5807605043da858b0b111ed601d8351028207442c0858b0a76267a3a2c1b1033105060e88a22820713e487240f986ba16a42d885ad020603e42f4803b06a205043a286690cda43b48db91ad10da23d435d81a7037e068c741825f058e1ed437186850cfe229627084a28e8b0d740a085a90b6203e445e8745235e46ec46490ee8e8b05041ae85a90b6216b408180f90cd6470c87d8fa1239212543a288a31c0a3a5c4bc887d85de3c8a0a0c35d0b5216c407c887d118622944808141050a04f40ad86412239050607c835d0b6216a443e88a50b5a040c09185e9217a439c0a0877905a6488c32581a7048e27246e0890504622a044b949058ef2488c123844112f2087c1ea81ef11661b7459e4901a1da46b4466c8cb22452296461887d06ba16a408180f90cd6233445281a7037e1de4910912b1cbe3db43a28dcf12f20bbc77448a58cd60d742d485b10b5a040c07c890122563e646a5877905a6488c24a824711463a2c0d68573120a19ce11888a50ce604aa482cacf043e00e40868c26920303e435d88cd8cd60d742d88103205643147ad8495244607c41ac83d707a22b3c20b890b1dad230e43e835d0b5216c407c88fb11863fe44658fce918721f433588c3034e1de47ea48c386ba03e42d485b111f619ac35d900690fb0d742d485b10b5a03e40d988c3119a03e41ae85ad0b6216a443e81b31186063c08181230bd20d4481490e702823d4c39d864b0a8e370476a8441159e21c41ea8e5103d214a407480d9082a11dc45748c3836619ac46192030d764702461c18f024617a47ad90f121ee12543a288a31b8a151c1ac8e5511863b5a43ec0f903660d742d485b111f628d443e86bb1ff121f63358f2f092a228c335835d0b52040c8038eb11c621d1443e48fb9f8a19ac7df48f58b6e19b4335913291ab419433585ec917b193434fc66b2021040e07c88bd02060d742d685b10b521a7c86f91972322056c8f58ff08d3f0f7c34f88d511ea0f2427e88fb223a46b432091ae91f7056c3d888f7827a0a1489148f59ff23f3c0ad864d11bb30743bc48d58366233690186bb23551a7e1ef90ed21ce19a487788cd217a1de40d3869e919b0f7c0d9869e820722f407c866d0cd60d742d685b10b5217c48d290e3234e347c68d919f0206446c465c05b2445230e1eb8216917b03e445e88c3209a3e9433885a920b2414c464c2851815230e3358f3913aa414245ec8bd05370a6c81448bd8b620d7243dc1591be121b60ff850e8f4f17448dc4781857e4842330c0f30155077e07980d481f303e41ae85ad0b6216a433081df0f0212542f8866b0cda42cc6358c6d18de42ac836909b216e3ed413681031b7a228c83d8e49244606b40f883a913d213ac24484a506f6105c220890b1d9d1e063c081df8cc20d742d485b101f200ec1a8866b0cda1e9c24a88a30be221ec43688bd03be16042c5896f19862a9429d41df80762804895913304ea179c136813502a6093c6e781df14420d3c208c2cf082248da45ece5f0cf23a5a436cc9b10d922467ea8c15140238c243dc5a90b6200ec43d82fd21e2438c72a826d04ea371409a81a714a625e476b487d92f2368243dc5b10b5a00ec87b91a504ea04d41ac81a707ae28d45678f1e8f4f03e4335803b10f61e9c451848b0e8d21ee1ae85b101f219ac7ad85ad032a3e72436d0c5140239523d3cf6d17de2804711474780763db45f78a010e8e0fac711466181f202cc07c835d0b6216b401d866b0cda418c81590650bce0bf481b922305a619823c0c1b501f11d66335909a8a2f30ac2208517159d06560ff81950bcd1d5633590508e8f09d40c4899b02691c3633685198cd63e82273c5e702a604f4256c27b054103e607c835d0b5a16c42d491ab213e439c8298f8d1ff246b401d84ad23221c34694803b140239f406c84e70a323c2a256c03b09591ce627e83c881c71a0c071867e8e1b0bf488e46dba33219a48cb46cb8e7e19ba356c44d06450a8e570817302660a8c09844ad850a0f7c25683c70c3e04fa34cc6c30d170c4c37b46819402073c29d4465889a089c23245f384360e7228cc5e900760d442208c2b159e0f5450083d70a520d5420a8383072715d42c184bf06f50db6157874681f30e4c1ae85ad0b6203e4851836d028103e61ae85b10076192c07c85bd0a3216dc17e85f30ca319a4876464d9ffe148633490008a3300ec28c86691a7e09d450081351d0a069c32845198076) (ReplayFast.packedGroup 6 0x1642109c2210425223e447889109f213ec8a64891a2ae13f48a1488fa08e40f427b903a90fb20a4810901909ee405a414d25109fa13ec84b47fb8b6213023dac2cd24951e4614681488207040c877902909fa437a081c10309f613dc8134103820640b23a3c74701691e363028aea8ee749a42844761898212fc26c837c8e8f142429483d08e5707340d1455d80c21574032447f88fe1992077c53901dd1ca60e3820f03411b460ac8b6500211396342867d09ca0abc3544099815e026235bc52709ae15342c6469387c20f22209c36306c2135c209467987f60d82333d107041242e232bc1fd040643aa31ac66b1cbd17ce27d81de8aef19ac71d456f8cd6385a2acc66b1e3d14fe2d4834c8a63056452d853f027513ce0d88a3489db166c49e44c58b5242aa24ec5a92255126e2d686568193051c06444918232127223ac70108e911ee380849a849b11ec126439b8df60e6a0a0c59f028112362d78692875716a41d5432d90520cb21f6c07d0e26113403191f50ab20c6a109c213069d0fa612b86668787166c9234393849e0be40f54387905217ca1b4c6d90d850af621f8b0a800f001c01842a3887e4a4a136c5990545085e2d5834c829f16ac0bc814e837705fc099419588820e020b5c6d90c2d03160b580c5018d05ae0ca866b02d603142f88ff6832b19ac0b580c5120200ec1c38495057a09b410b88a3182a38c413a8195249226320cac03b0b220da47e281950375085e0c7803b0b2217a47da81b3114638c41c985ab0b5e401c806864b0f8e0d644e48eb107ae085c6d04393807616441b48fc510da06ea15ec387092a19ac0b580c500760af44518890857b03143358fd512020314335803b0b220af41699223182a083c10c81470df2098c138834e857b2404062866b05a6488c3bc81f1034e23ec2af8fb482d709b40b580c50cd60e1c7fb849509f20af21c3c0c5111d0af61ab8531091105ae48080c500760d442c8866b1e5e125415e85ab201205ac49e82fd1c610af6062826d0cd60af41b4c735200d0af648080c5070e09b43358f2f092a00ec2c881bb11f640240ff82bd0db21e441ac836907ae189c324860e870f03141c3866b1fa90e1e062890105a619ac4c14385883e129a136c393018a0b120ddc5a7201905f613d8148818b05f40dd866b018a1ca424a83c320a106ee0be866b018a223479c417d8cd603141c9904a818b19ac0be8495018a06ec7c586b106a614d20ddc1bb0cd605f424a80c511363e620ddc03b0b2219ac0be84950916240435585ab0b4e3d6c7ce81bb1e9a06547b687470f6906ee335817d092a00ec2c885ab1eb603142d38f9d090a123424884b112021ac41c5838506a636543698ea717e22fb41b9841710e2388c0dd89791ed906ee1b9841708520f544a2856f0a0607c410f810d027e04ec031828104fa0554035873f037600c20e9c285149505f6335817d018a12c436b86b706e60d64358841707ae0e2c1e8919f1bda21f484d417d818a12c401d86d702fa19ac2bb85910b56467c3688f8a82fb031425886d7007619ac2c8857702fa1ac41ac8389070e0e142448ca709e613b48718d1f233e1dd42d38761234a21b490181b107d905f606285770076164433584b10dae24041a890e322361ec41698911233e3e2c8d185a70f1a1dcc45191a51bda0e0c73c86d30c7a3c1a062c393007603143358591098a3e040be849504da378c0e983e92125074e01d84c5072619ac31a9111018a16440be8f81092a09b46f185af23161cac8c386790a8e228c77f81d31ce51cae01d8901098a0e4c3358635222203142c8817d1f0212541368de30b5e462c2d583510db21fec8b984f90792017c1eb83e11dfe183c30b872b1ce51fee36c88a502d6099404d8e728e57094c4b4866483a7074c1ac46358076164433589010726131467d877905a6488c10c81470e56098a262c66b018a0e4c86e42fd84ca026a0bed0dd0b56460a062c393018a12544dd416b95260ffc36c860f0c2e094c63940c5826e24041c9803b06b20f5c06285b50cd616442d982fd22e619e427c86d707c205f4849816b1ce50bf61e88417088e18ec77f9223045e44420bec15b025204f4132827b01461fec13140c5872619ac8c1835907ae00ec1c989010cd616441ab83830b4e462c06291730cf20f8436c8e7312e2185c0eb9110818b16442d3918b19f60f441e984170a06140431a8eff0872163435180c521260bf42f38275222205f409a88c32445031620b85910b4e462c262911103fe21b431391870c920312262c77905a6488c0d38911175213121e1c4b106e60d641e18488931b04cc09a816f03b1262e08981170149178e2f182570cc50a8e2d582a2920319b446a866d0a321a7c48084b10cd619b424a86d7234e1a7c446890092ff107c50949018cd619b41c9918e8d3f19b434f487d82fe179a33cd1730be2461a1c9c39301f219b433586790f6b3e847cd86eb85a6244233cc39306ba16c42d4866b01f219e41c9835d0b5a16c42d4866d0cd6125437580f921f6471c8e191c911aa469c3da826d0a6a42dc70282ef0d760f5c1f08f23034e116474b46eb81f200ec33c90fb238e470c8e48901216e21f43758ace8cf30b4c91181f10cf225fc48890f293072444804497f922225fc8de40c58d321b6406249738db2183a1c9c0f90cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9c5b8838b16dd114608d811f08a2213441880a310b111462288a55013e24ca228c0a1013a254a039c0730fde217c256845113ae01ca228c7ef00e6217c22884ad8b6216442d28599119111462288b9518062ffc6038421187a0dca228c7ef00e6161c2bc84c30b16114442f877f095a2d3c3358b40895b1fcc2568b9310122f6a256c7f3015e1efc50d84ad17411fce25884b91a711dfe59b8bab19f62f5467580af09661efa34dc69b0faa3322385c5af178d1bce5ca8b2914362e4a36ac853109e1a3c42a469b8faa334c1c88b348c9f07f465e463b8af2160428380088c0b062c2f3407380e6048408d80610ffe018c31d881c8bb70284051882c80e701cc0d385db00120adc0cc45db8af2160428341ed8236047445d8049110101ce0f685790b16114419b80730ffe1fbc1a28121023a0cfc1a48ca918ee32945d0877f0bb61fcc65284210242046c0fa8205067e0d240f58b690b3e18143f883e11942473c1b046058c9e32d42f4811d02421f2c58f85870af20d1408d8111066e1834302880f0c8a0ba429286f30d52330c355870b0daa1a6c5ae45db8efe108430c85790236047419f8349066e0124440884903d62da42f4802712ae183430289650c8a176c4b04849824204743f9477f8842048408e877f0fe700fc1eb8a248eff04843f9811d117618642bc833f06920cdc0f58b690bd2009c50f860d0c0a28b43228a290bb70ba429283990de61dfc35585da8fff07b43f78579068a048408e833f0b160d2419b844f045630dc47781e3109232a465e8c77194a2e845b487ff041222ec3f98027144921263f788ef03c615e42c581ed089e30dc1a483370456069c090811d1092270c4868cf7192e2ef45c4842103fa2492486c9c306920cdc1158121023a1ffc4868b9d16a607fc492c8bb004e1fca486c78f032d23be19f834903d6048408e803f07ae15e42c581ed089e30dc0d388ef138632a2477c8ef19ee345c5128bbc91df212407e89bf175521266428a35175907b63f781ed034e048408d8349066e484c2d6822b197a325c51a8061177907b60d381ed06920cdc30c822b0242046c0308ba124062e7240ec7ef067e0d245e3859103d6169457f41ed8b1618643f7834903da199457585a9178d07b619b85790c321bdc3c7858b008e11541a4822b068a048408d811d023e0a3c0f688490fe622ec4938a07013a300c4e383d7004e25bc5ab478f868a0cfc1a48337103907b61a28337051e048408d84270f1e34740f68a0c903b080c1048c768fff107c2138baa8fdf1fbc1a4833f12de07923c6c5790b02142c3c647ef802e069c1eb833f0692079c0f284071996273c650401787ae162c2c08351002e2a940d385ef0fde03145a08c5914b6322a3f7c0c5034e048408d811d023e205c5a08c5917b62ec46038c31015e03cc0958cc510391cc6090811f06aa0e0c60b80208c172eac0ef8bfe8bc3162c2c08c1f08150d760b38161188d0b562bc858b0b52169c22b417f988a2ec200bc351067e162c2c0834906ba07ac0f2840d0c1618340bf8731079a00241a2833f06920cdc16a825f0b221b0c09980170bc2062a398c17f067e0d241ae81a707ae0d14090811b066e03140318b411762261458246b38af2160428445e18af20cdc398417f86ba0cfc1a481eb0c16079430683450242047c00d8019025a05fc484867e86bb17841ae81e3034e1aca3c6c009067e0cdc16a46b38d6603146458bb1146a32ba359c35115fe048408d86b3088e018a359c12102360d2419b8a6a86bb0d442f081e315fe0f5c42f835d1856031467589f116810d763c686b306b91e362f0878d0b62053409792468f1b17842d1878c8fab2d1c5a2838b19dd1e362c585e103c61f54918878c8fab162c1a8858710be0eec2bc83372462115c3ea85910b561bdc47787ef176e2d14677842d07161ffa3f7c58b06a2161c1dd8b470c96243450c8621156d1f562c5857908ae0d442c383bb0242046c67b8b4d177a0e2c49287ff0fde013c3ea47ff8242046c3ff48ef8b1615e422b83510b0e0eec5dd8b4919e6354c1c5842d1219178647783d7067e0d240f383ff0c1618142f048ef86a20f5c2c585810782102c30589c511dd275e2bc81210236162c0308063044e113a4e5c4eb056e00224e2d247078215e42c585910b5e113c61b89c4938f304407e8b94938b031469980fd176123be2c0858b06a20f04206840b0c0a075c0f181a707ae0cdc4e389cb00e623bc1a885870b16193c32185ad077225b44e289cf83320adc51b80089397048408d806307ae23ba4e3c12102360d2419b822b00c2069c4e585ef138d272e63380fd1735271e4e380fd169a296c64b49c79652296c5ce49c597320d524e1c9bf19ee03f45d549bf944a2e045de45e18bc217be090811f0bdd17862f09247167227c467345e196720d141a4818306aa0e0c1cb838b1a1e178467341bb8b3206ea4dcc24f0315267e93d813502da26fa4cdca7f0d51264613a85a30d0517862d485e0930749ec487813492e305d410a814c8ea3095404544bb8b3212ea299c5330ea125a62c7860e927b24f463181b11705251612881e4927b06cc0db8b5e92031694098403788f200dc19e8086806f00dc51c486f8b4621ba461c4f901a12296656866b1981226e0ff813a8a4f1b6463c86c50aa2149c28348918b52) (ReplayFast.packedGroup 6 0x4740618025174a203c039804516da328400482b7006a0662012c027184a030c42480f3004a207c0394025804e048408e8045004a2db2024c0b1109100d60db802982d6335a013c0270052012401a8849038203cc01283d106920cfc01181e503d6167c2c8884901e6011c2c38579068a04842c58337023e105c327890b00a601b40e281d108ae0ee42d7828f08a2006c3ea41d18242047c21f924706ee20c4233878f0042370a0e2c345067e0d2419b83790ce907061a2833f06920cdc0628b0281eb0cdc19f834506922c0c24484951791012601480270242046c1a48337023e0f4420b8049176230ac5608ceb06de0e0c1c58389168234a401081c500c10126013804918563112024c849009212cc2588cfa8093009c1e8841706e619ac67d40298186009c1e983d1101e13ac20b8029018a2ec2014c849068a0cfc1a4833700522c0c0f78a13185100d61df8345067e0d2419b80c5160900a629181de804f00a43818029004e0f8461640278052030c090811b006a203c0398c21185a0f1c0b58417187203d40334025804a009a01ac0c300522e5c01a8048822307c415b819a809301cc6108c2d078e05ac20b8c39009203d60db89a6806b030c014881d146e30b2014c0c310920d1408d811d066e047c1738035101e03d41f0802902222e4c06c887f104a027c04e921311e2231c5ba828e82230f84424811b023a03cc012887f004e03640e88be70be22f6a07ac84917b22eb406c80b181e6033c4e58852805300a45cd8b93175a479406c8bbb006600ae0d3816a8053212408d811d01e6009443f898501b22cac3988bca804b048408d811d005221fc01287d68053048408d811d005600a43e0403585ce030c039816b00e60474058803517b2344c06c83eb036e229a01ac11b023a0f8434984f9006a06dc69740b180e6212408d8111023a047c58f8ca917a232e41f080d91146229c43f802f104a125c24c83c7047a070407b80f508be02c2173c0c3068a048408e833f06920cdc27b863b00e61bd40228b7303320b9c92181b3170a05ae2cd816a85cf066c0f88121023a0114061811b0d662d4c033841705ce1f145c246b39092077c27c8b788c77030c40784f710920efc5a981df09d6207227bc2b70c7503762d5923e81871acc27b80c3077625bc06e470b975a13f45e240dd9092048408d8b8f16e613f40ef8b5301ba2a72061c4f701861c0e1df8b5a8deb048408e87bf16d113de1dd80c30dea30b462183e1079213dc61846f58776030c37a87030e7214d469f470387762f0a37ac3e117851bce42486f31a121a6c69f46f39092077c2f984f91a451a6e27e81de877715e42c083ba833b20b41b940c381861acc2bc8581194225bc5b6819d077714241e9419d984a338c2bc812102361604665850b09fa002442683cb0792034c20b802b00ce067438e40c38776030c4b78b6c8187063c061878c804f048408d811d123221cc01387d081870eec35980c3174a066c0f882030d36336c20b843f19922124372ca1119bd0eee42a86b3033607c444088590d660eec609869b8c0e01221ddc4170dca10fc37981fd0dea1acc42c843f0c0e22040cc81b1036e0eec628870b19e50eee20b8849142231b42c3858b10be0eec381864f0d351bd64248c811422326a379c88110b21acc30387ef1756161c2c58bb707720e2438146e583e2220442c85870af2162c19b86f508ae228410181ff178a2e742d8923904f62f0437287ed10be2b8437984a515791fb6011818f0242047419f834903ca2e6c3f681b113d522866b186691abd220635980c290b31acc42c83bf16a6030e061819a90b31acc090811d10aa2164303804490b3066c1018b8924222d9c2d7819910b22e140d9921316c121661e88859125e2e2242cc417160e2dfc21f91f916e121560c7878c8d670adc359485381e60342359c6b30011213e0a983408e4f08740d046a78362065a1dfc3bf12dd102e2c585810b2248342cd840a877f005c29d42bd87062052151c853013e299a0f7c80f06920cdc911872724460b4c4078349066e07bc11886a7054618ea0f7d223043a164429f8779057a0e0c2c38121067e162c1a4811f0786168c90681ef077e25bc00b801919a6335c66d815314dd21366128ba503be2ff215ec5870af20af425f8320857b203c1a48337244608c416980090af2160415e850690630d140908349023e006c0c5480f901e30ac40fc2d30c75203e40f8831101d212660a866b180d20c661e87f3180d20b65fa84b9187d207e5ff81210236205c640922303e226d467d444f8af2048408d858b00c6113c030481d85a60022407c121023620261b980dd882e018a06dc0dd01b61d5a3ffcd010cd233ea3fec6691a011fc621384a6889f088c227435d98522f5406c8b7085130a241ae8c908fdf0b541a6464f85aa2fa2233c78f0c9d0a260ac816118bd012e23382888093048408d811d00961fc402489c1004a22e2024c049009a255a3f4cd090cd634723f2c59d0c2d1f2e450881f012222a23e2c59f02d51c0e090811d0e0623843fe802513b91efe03980448eff0fe43e741ed8b5628fa025c121023607b4025877f00561f4402787e48eff048408d811d0f8a013c3e0404b82360474014804b004e21ca0f6c77f004e07b23bfc121023a1fa401587ca895b0d1419f8349066e)) (q (ReplayFast.packedGroup 6 0x2601c8c98800f16742c84005805200143ff8005181e15e42c08005000e142c00488490fe60adc3798025000e00a42bc8581000a142c00482b70de61c2c227878c804b0cdc00285790b02001c28580090f1a161c01484c310920d14090811b023a047c431896b11fa0274531828f04b6205c524808d1725001e003802919f600142bc85810a1234e40e083d4800f00a400287fd109212e41b98417000a15e43a383d4800b0b8c04f80291092001440780251a7233ec66184b113c2001c08e812108ba2e3408d80670e0e07c41948d56804b00144248121023600943f98808804b00a405040058b0e15e401484c3013e001c08e812108ba05fc0618073109203cc003811d024211741e086ab097201241b983710cc2105c13f828307aa1c1c27581df000a03643358024800b0b6c08d81210fb2047c41b800509a6212419f834908621e1c48e871f03d61d2459140c3800e0474090809f08ba2e345e08bef01b2012204fc09f091600a442480c319f633ac6148ce709661b5a061c8490fe615e42c0850700120adc3f480c30242046c1b9841710322ec44078067156632ba061c6d70611027e00385a10052027c67d80a18cd633aa04fc8490fe6001c1b8838306c501ce0148c2906ba01245d540298af2161c25f800700521694923800700520d1408f812110660d243028a43000d00a608f8007024220cc2c38579068a0d2425f80290306027c03980a1109100a601485790b0e12fc08f8007024220cc08d858b0692205c2d88321245e290c0c6821d08aa07bc91983ba813f15e42c384bf023e001c0908833068a0d2419b828f0306030c039ca4305122d14597815b166100a62bc8587097e047c0038121106621241a2858b06920cdc014828f0306027c91587130b5a1c642ce822924d6190c20b807301860a245968b29166608bc59840c39092046c08f829e80e70d241a28183109201cc07a80a18186028c050882a81eb04e41448b308187212408d811f10820274489409f868a0cdc14780070af20d2437b822b02e63124061809f029603d430e8072813f161c1a286a9066e15e437b8849013e219c5048a67131218742dc8d46813f161c1a286a9066e15e437b811b013e248c49d89390c3a1a3c6af409f8b0e0d143548849023e027c15186d5107e16e46a540c39092046c08f80c310a221920b9c58b0692198c33280b18b5248fa039c8490236047c03980b081eb212407a8c968297212408d811f10ce028c050883c81eb0a146af40c39092046c08f88650146028441d40739092046c08f85da8053001c013c5b12419009600383450242047419f8349066e342422e8b04802f107c54e400780520094003801707fe009c2d48c3a804f01cc0148025002e0ffc0038c2b004e2dfc5db804901b22f82013c0730052009400b83ff000e30ac01383d7143a052c1c1896d164e2ca4430804880e7048408f8073033a2cb2039c007004e00941eb8a1d186a16a4014801707fe30ea00bc025004e005c2c5858100e5001e0128027002e162c2c0800700e714ec20a4007804a009c00b80070b3e01cc0984095815e0252039c007004a03d401383d702a601cc59b8a1d19de05cc0e28cfa80e7009c01280170b0e04842c5811f0185001e07a807318a2009c014802507fe0f5c090811f19f608f40a9800719020d540ac82d4800f00a401283ff19f608f40a9802716e20f5c0e88ca5036230bc59b800706a90b564068b36847b2dc40e281d1190632920e8c029004a009c00b85790242046c2c581a30342205c10e82b70c16115c65f41c5909247ac64040f58242047c07a819d9846052a07ac07301ea212401381210236052c1c58b2b169e03645088049082e018c59440f5804e00a401283ff07ae03d4256835481eb009401383d70bdd01ce013802900e630a41ea84eb105a03d20a5c0270e660092039c417033a30a201ac3d70a6900a62c58581004a01cc20640278052105c0128027199630dc5d284270842336c66485ad0815009e0148417197e009a014c5810b16009401a840d109207145d2803500522db201ac035199607440a58c2483a321240e2cc2b0dca33220a5c0351996009c2758009056e2124090811d023e2e9448580f303e2014c29d81a70332328490a83d5189a049c0a9814b00322cd20a5c1531092272452d800319a631ec05282d5029500d64e98024804f333c2c0858b004a009c011840d0242046c01a8c2b1992018c0e0c7431091030e25d8740806b00d4013c02516da009c039c53b0bc201ca013cb6d004e030c08e811b110e047c41c85870b022f4c251808f12cd030e0618ba5109203cc61240c3804e002442485870af2046c08f8c2b199212f4258886312d602741308a62816324a404e884a804f00941e683ff024204742c58349004e4854650853b034e30dc5d28a3514a631ec66d85af032e07c43218ae124d5009e0138bf71749009e6128849004a0ffc62683cd009203cc0ef82b7004e068c0d3812b0b0e046c2c0811f17a6128c04680931069009e6268cd70242046c19f83491942079c0d98197123601343e84025824204740138025007e2db2012c027004a00d65d28029984a012406c8bd2804b009c0128849185630dc66484170dc9009601a84eb004e048408e80c3004a2e944078073008a2db466583c907ca00a201ac0270242) (q (ReplayFast.packedGroup 6 0x540444423958a176a186c5a50f2619ec30b429f815e0032129c5a9053d018e0348063061a094c5c543f394ca12ea186c57917210876246821d0e4e0534357830d03490f363368ef6873b19b47a74399815e277c51380a886f306fc52d436d8cd6454a1aec22d04961a1c118434f8c7606c40d98e12869315542ab8646867306c40df8ee4864f06fc0d8912c863b3bcc0ff8eda8627000c20a425984b211fa187c1d1089d0bfe210836e85d7056444d42e7869206c40d98e2084a711e41b04117869e045c86e84b121d9045e25984b921b1000e36c84350b3619f415782eb05e6000c129809f059e045a15ac5c518e5045e2cd86d90d8a1bbc08b85c50b210a7618e830f0d89045e33285830d51000e2cd86d90cfa183c00186a3022e0a7436481e501420fcc3fa429d84be10d211ac5570d15079636485510d89045e5838570818711b426b80c306d100861279264800710d412f86d90b36183c17584350f2a16440c4867d06da0b9c15784cb0c561aa426385730af6139415a82f3034e09942f486ab0d92141c1ff91ff034a079463a8945066a08d401088b30c3216bc2d6831306f2000c095835c8007000c41187c911d6238c47388ed11ca22dc4678117053a1c0423585430a3a0bfc19c4003864e1bf422a8003073a1eea193c85d011e2aba001c7a30f4a1c8c211839910b62ab4001877a862711d419387dd133226544cb89930a4a0c4a193c51b079a11a437e8455064e1e942118399135a150c4d2451b8fc21f7c32b87e288eb225444987c3112e226444e854308b6046432d43cd935626c44d489b70a3e0c4a1cec08f1022202c40988010a86198a189c54308e90b9e2cd86d9086a19f4157860f06261b241e682e68627132c2cd86d90cfa10d415786a90ae60c4c37b863717c90de61bc851b0739196e37e851d0cb510362bd858308190b9e36486c50aa20b9c283465d84a6199232dc771256e1b3a2b8c5710a521a62315c31d00251846294854d0141013e3c287bd0f6e013c3dc42eb85d6132e21a86d904be1b12175c16b0b361b6430884770cfa10d417585290aa20284351862b0b210bae0b5859b0db2184423b82af18f20c4c175809f0cba196c34c857309951a4e4ac86648d1f14a42a792528ceb3fb47fb84211d61198e22d83268caf150c22d86fd064d18ae2cd86d90c220bb431587e68c9f11846eb815b1b7d190e1388273013d18ee70481b71d9518a61fc859d24e21dfa30ec38b083e0dba305c66d1f8d18163358fc48bff01640e883648be301f42ae45ef80121d4423e83608bc30ac405e45db8b6205322e9c28523f90a7e1d1829e80931b642d0836102d6012430745cd8db2274218dc0630636019228dc15902ce3d52274c66d2115132e37686a9068619921aec46106ba0e5c1c5908e88c336bc841816120cd0de66c983791b0d0ad627482b50d51114623084cb0a36114413487568b7305640ad8dcc8b1b3b040ac8d7a8b1705640ad8dfa88771afc55c439f88760e7c1bd44ad87e20282237cc4b0cf2482423784ac886b166c482409d886a0272212c42503a210e43834041807e32cc020458787ae05aa2c0c58f0d0515e6237847d00c515a627c898086ff10e41e8429f8b2e0dfc1be829f0b2e096a089c1150226230a2b3c5a5062208a2239c64b11110176239805c8a9336d43358dbc8a770ffc30b45398cd635d2291c28f02da027a0c5c335051a062a285c42d129113de77d866b1dfd135e2a7846d0141134e0e38a81013d052e1248343066a052a12dc55504b5130e2cb83ab156a1dac19184d70a5e155414f80a0897712ec88f44bd86b61d7225dc66b225d12b60e8835b0a060f4a24cc38313bd00961da802515690af62d28135026209940a9809913be122c15e4029805203d224bc5c91211017602e85cc82e71fe4190846d02e5119e0ad812888bf0a9404f4105860e1524082430d861a04e222ec2b3013d1156174872e864f04542928937064d1146265835324b1113e1d8924c886710cc422808f139910ce049808d108d0c261848e33202606dc80e400988f2002217bc45905ee00fa03cc46b00f110c62188413221e06fc72c4431a12239040db9070882706cc0d88e7088173b5432b90bc87eb0bac187809e81eb1c1c2ce8c9301ea1dfa1dfc0f507a50eee1fd811a87730a1425c80a8875b11cc3a843a1845601a21cecf3b02c23d1a1bcc15b1b110d766d885ff1b5d0d3e7de8fc5095e3efa1a4cf49036e38721a2c4a106c90cfe28083d2866f06c47294309861206fc0d89034861338e40d98e3485cf15ec35442e38c1e091612981e480f3091403c42d581b2214a0bbc07f0b2105d60ba8177013d0a8e29c82fb24fd0a7e23683ad06c10a2646a866d0bd909b63358ee8842741ec3359072800b0014109425b800a104a11ec005133d08a6002898283df00144c640e5800a03920f5c00504d905060028140835b00140d641db800a0fd20ecc0050acd07460028c94838b001466340cb800a032a0e0c00503b1067600281da83070014634417f800a18a20b9c0050865052e0028950827300144874121800a29e208fc00507410476002839c8237001452f4013800a004a07ac0050ba5030e002928c814300142c6409f800a0d3a04ec3f107a101ce002837b0d6e0f52024c25313fd00a62208706804b053c2b482a715e1) (ReplayFast.packedGroup 6 0x79c044810b039e054418c834921fe01440f881a524460adc2f9914c8633023c097803b00fe0d2c3368318869707f429b4349a07607648214319811e04bc01d807f228243f491181f10ae1079e0e78527021600ec0f38319082e129c445865b11b10c66085866b039e022401d858f06fa0e0c413808f025e00ec2c7815b0f6230cc2e081f1130e132a0f3c08f025e00ec03f8fd7207203cc27c85350b46034416a83d720fa035c7308043034e1aea0e7c08900760c940854151823a00ec03f8fd71fc207647ec410b80760224866810b0b4630cc840410b807640f47b9808f025e01fc89b811d22a6076404490cd03e207f48808663034206949119081039e0adc44792071cc5022608e808f025e00ec2c7831903ce0d241d391531fb640f421f84490216022455881508113098401d811d22a6087488091431fb6023c097903d01e6149c2c78543078e0f2c485908107ae13ac44781f100a61b240a6875f00d60a8c2cd81b301120d2a1d3c03b074e10fc3359045094e452a1d3c11d08f90d261a481f109ca00ec03f85368693023c097803b00fe44dc2c7815104f63f5c81c913f096619820f3c03b00fe079c31d913683cf163c0f381f1023a00ec1c0817f094a0d248a9851f1fc10d262c783490ec10c662c7841703ce07c40a885b5023a00ec03f83a71fc23f5c323837d0702102418c43a78b1e105c0f381f1023a00ec32b838102fe12943b083490a3e454a0f3c11d007601fc2c781e7074e147489e838102fe129428fd149023a00ec047812f208603cc2ee85268a3b16d40f383a70a3a00ec03f858f0a6e147c1c045378b36168c89d850f20f9147e2c7851f06fa130228fc03b0812166c2d1866d22ca143c845440989b2163c20487608a3b00ec28e821d05151476272811d0076441c821808f00a204ba272c11d007601fc89e821d21f90e9e1d381e6881315d42ab854d0baa10221d3c03b1169079e01d811d22a60874880803b00fe44dc08e91530b1e0df41c084d90b6a240c3af89ef0b3637541d38408823b023c097803b03ce14dc469875f0a3a0474272451d811e04bc0f3803b11a6166c29b851f219a082428e44e589ca498a29bc1e70a6d147e0f3808f025e00ec272c417084e05fc8a1411d83e2080c08e910083cf139401d81e689cb139428f85550076253a28fc555011e04bc31d803b0a3e242c20b842702fe236a28fc555011e04bc28f863b007607c4101811d1295155601d88b50aaa023c097863b0076151c028890b082e109c0bf90fe8aab147c31d808f025e00ec2c781f1040604740a88fc904f6198425991088a3f023c097803b0a4e147c4a68fbb204a168c07990670a8e42e433685552452435a28fc525011e04bc28f82090c76186401d858f0b6a0bbc43788ad0bd2192c02880f3045a498c20b837d07021e7c3c1892c8a3f00ec44588d90b2a196c28f447d80760db61b69166870f146c840408f89ca023c01d847d219a0c9633590d4811f11f401d807f0d1a023c1c3828b8cd644220f3c66b2089023e2928657064a00ec2c781e70ebe455404789ef04c20a2c1468dd512e2027c33491570dba2aa20f3c03b03ce0aae336825d8cd645aa0f3c59b0a4a195c192868d0a4e048c01d858f055606cc047866b04ba098455489ef0dba376c4b881e6855700ec335916284bb163c4d7825d04c20a2c1468aa9054619dc36e82ab013e25c405e4387a26e44041c390cc88fb11f429285e30c6e198e01d87b1220118de23e863700761d7a31bc5e3060614922f1c5e308fb18ec31b852508fa19ac01d86bb0f6206cc884465b807619b482388cb060640ba304c15913bd11f601d87b30c6e00ec23e860918661ec40ff894a88fb16d42c7831f0e26113426c828708fa166c20446578a6e18ee01d807f0d1118262cd9160825f00ec363408f8b1e1822028c0f30a4e00ec2c7890b082e01441c0817f00d6129433680a7015a02bc0478dd3229a00643bc8153034e04bc093907e8ae300ec03f8fd7207203cc2b885a320f918de01d866b104d178e01d89028ae3149c01d858f1216105c2aa8537219a0e043d884a50a3e029c19185708aab242c20b803b00fe163c2aa90c9070205fc25290cb0bbb029c047c4f90dae023c42945798b4641fa2b8c0af1ba915563d885248a8700ec2c7805f0aaa02bc2a191528aab03cc01d858f22a637542a180ad02e200645eb806b1229150e07980a7014a129413d9293105e054229bc03b00fe44da293c03b1eee00ec3358f728a4b165428f431180fa17c418880608a3f00ec28f915c8a4719ac8ae451f807619ac8a744e58b46139228ed26322a1139601d84e50a3719ac84444e5807642020bfc58f06fa163c1c083d502fe0f42143c381050e0c6a26bc1611801134e2f185dc863b132c18e8ed28997199c0fe820321a5131e2458002891b19fc34284e1176911fe1c8816105ad0c5e18b810c88eb383c0d88ec68497091c125853688db0694165818288d7028425184010cb2183a234c5b104b731c41d2846904b60df2234c0df14b911562938002889f0a942914433839a134a155c4330f9501ce2208072847b169411e418b8666062a114c5a5045100861558020887716748ff4435858e1caa10ec5af04390c7e2268b0a85e30bc421d430d8a52135a0f1c40703c60c3418f408983d2093c548401588fa)))) (q (q (ReplayFast.packedGroup 6 0x17a2042c58f0b521c2c380815b038a16b40758acf07a20ddc042912124e63c3a042c1370e162b3c116815b038a1584042818712fa0bbc77783971afd02161e98acf0e1606b42c18041010a0bbc3328ee10e3a480c0d3861281d70ffc075915301f246c2075c3ff07ae1c7458a871f01d6480c0d99151143a37ca075d1231f9e03ac6e5471f88821cda38ec2ef1dc221b478647018b1e07142d4870107fe0774549470b838a24d446587008e0703e47fd4701a29e03e48d446f5a24201bc78746af888211e418d443d887a1a8e28183d4899b0c642668e6d0d5e169c8bd91790d46488c3d68fe88d5f45d446588c122151a8e4bc910a8ba70b4c3bc922305f21aba266c3190ba60f44266917503ba1a8c8bb44cd8ba60f4419f858f0b4e45ec8bc84cd0dea377a2e9c3ff22ee174c8ba86a391960c0c88545d38b1e169c8bd91790ba6140c34786f50d46377a37ac1591136237488546a39fd20a148fe86551df5174e1fe83d5099a377c0ac889b13d2442a266cfe90ba63bec03e834b0d460edc2718a3313da13320eec6d902d625a40ee8c728ddf056460046a182d21a82372c1690511190e2f6816985360c6426d81690c861b94335901f0dde418c378c5af20551bbe335905f018e056c46584b1206e28bc40c8dab1d7604ec35d837303e206c420b91f51c751b9680c90530dca056c82c91eb1f49190e378866b20c616b4825416989b61bbc37a8168828f051c10c864304c51bd620f8a13018d1bce1eb8a8282d3107c82c8a1102d11bbe14d83190dde19ac80f905f0de619ac4658565206d1bce82585b120551bbe14d83192032414c37788cb0aca40ca378d0570b5a4122377d0290b624122372d0290b5e415a36ac40700911b461eb838315051ade34a837285370c642d5829b06321adc14485a90b4e136c36886e50daa418a372c64102d11ade18c85ab0536136c18c85a70b521adc831904b0dab4164367c41f0796121c1b946b78632169c36786e50daa1adc26d46e58cd640ca367c3190b521b3a36ec5d320b11b5633590568d6f07fc35b813e8da3412c367c66b20911ade34a91d68d431a8481046b389722062357c29d0d8a079437b46a18cda40622e4c1f10a1d11961ef85c887d30c7c23283e913651a66121849f0d711a36121849f04d5096e2d0825a8d1706c452d467b87161b4233bc1b314b5199e1ef8a248cc7069c095402b87ae00aa32dc3831465195e33580c5208905ce0b982d8896712cc1428a1a8027004c0d2409981960b3404c44db8eaa4132269c4db09a5193e281850104860ebe1d983ae8c770e0c03a426b84d6006a271c4e309be006a038c0710c76467421091808c7710b4213916e8ab7156c3784637a23607fc8d242fb89161222077c2fb01dd18b62d0849f241118566e08df102b636d221cc617087218522c9c3cf023b10dc08e447188e21c1a21cc593100d0d2e21c834a85e30f4c17881a48ac3186420582090ac10bd61df83d0855f02fc354833b055e2aaa05fc58105ea19f205ec0bf017a15cc199810c8c233c343258f0a85eb0bd4371460d8c0e39fc0d890a08c0f06dc2bc8e42849f093c4bd4517813a2c5422089770a2e01cc2a68c4b0b1e29a404545f3a36646dc32591ac875f0ebc05045e983d232dc0d243358b4211ba045c31b01162e2c19a8b0e809f372c7b28ee11f9e02bc02744ad87ee12b22f1c60f0c5a16422eec401075e1f3a2ecc383061517565678529162917261e4848523bd155632784610aaa059c867459582a647aa2c2c2bf0be50fa62ec83e88af306fc0d98e5a81d70a140754571850a19822abc66b1c9115560ac8460869f05640944339869e382c19c8ebe8a87065c0db81b31c7d14de0fe84b482df05b40b7809e8a4f0e8c18f42f780fa0bda292c3f9084a0d9222ec6dd0cfd0fd6127845c843f19ac8b342118a96137c05040138422087c00983f50345147e3348e8281330b1c2c2809e812b07f44da8e2c808b0f5c0958099012a069c1a980d7053e01ac022451d83e21a9a26ec4dd0c21132e306839285f30be43068cb6898b0f5c51d43a7989610e41d3408f866a023a224c3ff158105360ba814c807b181c01e4409885a28421a4c3e51161073e20f8a10815b00ec0e240a9815a02a428d803b00b2073c33c83fb18960e9c1df41cf839e0d2405484490812122c26284cb07061ac405484e58cd63ed2265d08f1c8217241da80d90b0236c413280951f5513160da80a888fb19ac767444980760d8c2458408887f19ac83644098152073c38b866b1f6a12c435040a99f5a073c846909f0b563d14852906909720a1405443a78076482433c8c4b06fb152c26f834b888a02821a4c0b3203102b606281cf069216ac85280c5211a41a40628fad09720a147a280a994360dc40548db5070602b44d191ea8693031484f41cf839e14fc84f4319807616420f3c6692111073e01d866b098a16420bfc0f3015e029a0a8c051017900ee2d0803a825f0fec560411d88860282085c66b2095023e12a855c81130364457405185622c8201dc525023a023c097803b0112042c0e781e706320d2402881fd02a20764619857882a3023c0978151023a00ec8a4817f082e08ba028c08f025e00ec08e81e70112042c0e7815106320d241a581d9220e01440f881a524460adc2f991688697023c097803b023a) (ReplayFast.packedGroup 6 0xed43bf83d71eda02ec89740a1810200a405081931cc6396c1238e7d0aca2b241bf8e80848f091c18ece8103fe04fc71582851d05091e2da88c516b1064e05080c5113d028604080a1048e064c17e91008327064c17ec1b11182480c7c691ab04db0dfc8f14247848e44040d882fc848f064c0d8920311e6099401d8b591f22091c13642fda4060be6396915285d707c4032426d8e5a13b48d841939eca091c0c9911e848f0fac2bc91e2832713b426382fc8143028433580c5221223048ae40a18cd6031488481b124061cb48b34081826e020404ac31905a61de4911824718ba0be431c86c48103028404a8081032609b4708815b1c1a049c07a833884db09b44608f0a84db230428241939db6382c771815b14ca03d477240958142064c136806f01290b5e2818592812b0254745426d89e6064e0c98e5b0c6a064e0c980a100520bac13682d7223a447c176c15b14c90b5e3bf911d0706056c16b42eb8cd609b6895815b14ca03d4897419381020a2c88040a1810209b40508ee105da064c38c8d7f05d63c3a0c9c58d1136064a176c08104da028477082ed0eb60fe419c871924063c3a176ce0d0362480c0c9c72d1de502861368193014207f4279876d1add064e1368081005202840fe8a4b0a1e09ec0c9803b16b20c743698e2a814309b4040802922021c64050426d81020bb41938159068209b444d8c831c1a1c6470a434182b249cc3778340877f19ac8984341807619ac5ac9130864f0c9c6bc8d6b1af606c438c92031b010c9e19381fd149609ec0c9853885db020401482ed04da15bc0d892030cd63bd438c8f1e85db16d417681fd24e6292c287815704f6064c01d8b59063a10b44978ca300aa0aec15c847a863b399c2678e8c832706c44798a3d03250bb6176866b22621b4c7ea42ed8e320a2a0a5cdcb1bea21b46f940818296020401488cb018a0a767fc8f0b235a061625c8570829704dc04083190b4e091a040c14b010203140c281fd18663fe40e2c9b52359061678588c11c1d052e04080c50052448c88e815b07120b5a040c14b018a00a4040847524063c3c2d38176810300a40a580c502ee07f428785a7010246c43068a5282970314770834d005203142d380a1a2421b4c7ea808b885a1adc8fe40818b1e000c36c848b06b20f5c0b58969034e1714959812a80530a74014843d0142020456784410e3502061df81c501020284014829d03b204dc18c9223063607c42aa8c331de230048ad4081805202841cb829d035a0764040813700760ea4056814b011603143bc803907a2105c91181f111963bc44858fdc82970ea42c185a909a60eaa050c029053a04dc050814b12ee2b3c220811f0b520efc2aa818508f20d04032418592ee16a408f8b150baa110456781d9078a105461380650f160614606893e830b0be435f81a281430a7421e814b159e11042ea80a082970a7401481d9026e091a05dc1bf23c5022e00d801d0176052c0c24029853a00a40d681d9010204dc04581c5063a25dc56782ed06260ffc06285551136376433b9160863b0714045829d005202040ec8137015a031418e84cd18663bc2266d27302b6148a0e2c53f0539022e14e81d9038a25dc26683bf241a022a266c34d038b00a414e80810b1e071421cc0c505150c4e22085730ca9022e8838edb05de440a014c319053a16a41898029159e0f5c08f808b03b210e446085651cce28746b944398a8a226c6418e8881172c542818acf088216e4045411f962a140c2208acf0a2e047c1bd43278cd6373a045c13b03e2019423c808a80530c4c14e85a903b200a4193815b118215949398e14864f1514939889b1e2900a6040829d03b216a418984cd0b7210e4093832700520ce2193c1d900520c9a21cc5a909ba10e40ad8c830aca031473344398b52031421c454582b2162c4bc8d7089bb133409b8c33018a0c72266cdcd1dc61bbc8944313853a133456784410baa2c5428180a18d5e02841d4837b00e6145c18944cd853a076404084cd01c213740ad83270672151490185588a8b382c5328ee4864f01bc0ad82ef1cba0c9c09344dd8b521374282c66b1e2d13762c7876b07ae03841d285a909ba07f49398153003a143c0358e87036200c226ec66b0939133614e85a903b204dc1df831d186610e6732910309e63bc21cbc65307fe2a4c2828bfb03ae1afc21c437f87ae2b0214ec319072e020414e866b06fe13343d89182899b0dfc8888e731182460a1bfc5a723150a761cb8081026e186414e83bf099a16cc335858f227e174c1bf83b187a60cfc1b0850307620282266c3bf053a0e5c04084cd086219ac9019110899b19ac89f8425884a000a14ec619072e020409b84cd048f0b4c3bc9223048e08c4198829d0db217a2267c3f90eb513363358e731dfe13cc88843bf818a02021d0c66b23150e5e04080c50d120df6176831a86ef19ac888431b8b1e27941fd83bf18950bb62c789e52412312c02c837c810b151426784470d6a323c111926b05da1912040c319099a16a42d68137010a03ac1bb8081159e0e5c37a408182b602047408c832241020609b83970882175458a801f8a060c6c23c808b014202041d4837b09ba007c0c28333021a0e821cbc2ef1dc211d490143778b5216b473e91ab12f24472075c5ad05a61de491185d3048e2b3c11883311222)) (q (ReplayFast.packedGroup 6 0x26c839803b1e8a1494306920304da428a04dc3190bfa00ec02c80bb0b65022e01b80850116072431680290a35022e0458037003e0214014866b0076020404d90890a4a04fc7a58fb301d6241c6dd413f95820f5c7a68e49116242c2075ce471e963ecc85780d90d6206dc016838300d61a3204dc029003e00dc042808b010200ec33586ab03fe226c8e99203027e05740af82b705760ae413d826304ca03ac292893d05ce026c5b18e251c8a1d34509864b0f5610a4374409b8652026c7d8848b03031ac41c1824281d738fc79f85430136131c842408b806e007c0c08367026e05dc16a85fd0b650216062801f005207e4014808b003f00dc01480eb003e423408f9080803f00dc0758029026e021400f81c90ae6074c0ec8acf0882047c18990870e36118444d906e83a70724316907c803f04dc00f80290e2d021601485b5035a0212075c02901d607240e980c5213e4234567831307ae28746da41d3805206b4062908c81d700a409b81d3018a423400fc1d912ee2b3c22085d5162a03ac00f41d3805206b484680290e2e06b62d48976806f06b401b802903a6076c840831b02ed076e014866b052642220e9c1ad03a600a4062909f07123eb403a90a483a706040d6c0370052074c7618ec7035a03143168ec083a700dc01481d3211a076c056908083b7076485182091f5a03e448585152141074e01481db018a00ec2c8831b1f52074c84441db818a076c149c31b2419076e014906f24463ea40f889b5211100de0148137006e0a4c14e81db1d8e02540149073213e0bb43038a3485db00a484090a10efe0e0c1fc927306de058420b8db5079e140428183ae83b7076c014847c83b70a7417680290aae07f401483290cd6422407a81da85db04dc04a82d58052038214ec293006e00a409b80c51c86025483980291d8e07f484f8389065242842638356852700dc0c0c029011716d4040c0a902ed00de09b80950116020401b8180845b19ac85940e18cd641ea01bc029006e3b247608ebf1c12076476681ff113605841948d7701c23b2a01bc02903b200dc0fe822d2152391c8438537065236ec07090ae845b00a44978a53056e069c01d8591045a38940e98e48845b07f40ec802906521f9c0edcfb103a642c201bc13703b208b40148e3d20ea41e479e906f0412300426b80d9013a054c6d6920d074a038457c858f06c241dc32f80370c9622fa0c0c08b005241f40148ec320e228d407a84308117020401486ab0782031484f8ec71c86423483981d9214607f462d8c571e8a49cc8fe892f0526057413d82b705760ae4131874d1f5a09943b7890b05aa026c217851309fd020609b8095010200a429f85b5010b41f40548a3e810300a40628ec71c86423483981fd0b5248fc19490a08053020404582ed0052076c298839706ce04dc0c08085064d06060c092231b3a07c414e41db8102022c176802903b60be41d39101229e056c09d81ff024e454c0d9844922a10be60ed81c90ae615ec11782f9061a1cd43ae865507fe111c8d4886d23550be66e5911d10421d720edc341074e44040ed815911360be21a0c1db045f1c9420b83d107ae27c20edc72d0392076c1178dcb1bea07fc14ec9b51bed08be0e483b71466054c8f59123113646da0edcfcf1b3a21c41db844714663ff40a9889a839307241e883d50a06076a0e4c4450696076c19f408b81160bb401481c90f620a720e4c03b0116020409b82d30ef2488c5ac81c9034e19ca045c02901020bb4045803b06820de4117846f1ddd0de601d846f1fb508be0c29123045e07f420b8c331896453a1a0c73505390c3639a8df081170bb4014872d01160c347708f0f05c23c42186c6d32242074c8db408b8e5a3ff47ff808b1d590bf619f875c85db00a404082fd05da0e5c186808506ce04dc193c5b306310c3606283a70cd61de40d3818114b6376a0c0c2d308da01f44388181088a28cc63083b7061a0102176c081060600a417e82ed018a19ac19388cb22b90c9e18c92230b4e07c48b384631de90c761778fd285fb020419a82fc86070df490642fd810200a409b8303063a0bf406288b509620c9c1b9841707aa21c42758555091204ec09481270126064406943278962440c5178dc70e8621c218ec08100520bb425882fd111a19ac8848373082e2a4c8b1872d10da0db2181c029010219ac17682fd0962284c20b8a9307aa13ac244849522123bd43ed916285fb19ac0628f7685db19ac0628fe28177174c1d840818102028616987792446069c0f8855e8103020405080bb05da396c17e8e7d02b6049c212860c85fb1c6418e42ed85fa0bb405d80a1010219ac1238e8b06063a3a17ec2ed0176028404085970e3219ac749886d0a4a3a3a176c0bb0c69064e28181d08177028404080bb05da0bf40d887192406064c6fa8379084a46c2176c2ed223a056c532832685db0bb46e58379064f109488f42ed8b2e064c29285790975064e3ad8ab5076a0f5c018806b003a006c0c08af0817700a4040866b014202ec0d888c12406064c7cc81b123c60f5c56091c0832719ac2cb87190326380c1bc85252389064e3ad83d723c63e7205dc0bb0325091e2ce8524832701fc2928193048e056c1f942479fa2449c35881bf07061bcc8f141939ece0bb47b440bb8cd6165c05d8dcf06f2149489740bb8eb6) (q (ReplayFast.packedGroup 6 0x496396836708aa0adc12f8261098246dc0cc8285097247ac0928a448123025400f80bb0e5a00a408580912202454c20f81ff2406057c14e40918e5a087c14881f5053a46c48db91df0c5e02441dc429d839e21b48d94291a242073c89140298522094c396801f0176442c8bc920323a606cc15b8028852302ec39680950002007c1489153226e4404058886d22a10a4614891790b5202c433891b085230a442d489db016219c41eb83e1223e39fc44d920302b2069c22c8df28523442c43681f522ed087e7c88f6510da07d47c7410b8e5a087c085426d883e2e04368836e843f3f3c7fe920310da2e040d385871ff5042e0858fdb04a63fa2085cfe901621c0a05dc095003e1cb413680bb02d213e48f7835f018a087a05dc26d0a7e025408580c50d1219ac05d426d8a7e025416280c70cd61cb411ac385201902ee129853507ae2a0c3ad83831f0218246f14095803e025405d9223232e1eb47f840bb8e5a44548ca919705c23fc204ac01f046a025429880ba812b08d4396801f01760564136889b012909b67b1911b09663f3211ac235156a127c1da875b0e5a000400f826d0d72174a136c66b223618dc35386b91cf108d6062801f12e908261f089da840f14bc251420589aa0d1a0fbc1530cb507d622a8003056e122c0cc802b06b107ce36182350d91077e25784b11fc5074e00f808a8003007c000816882bf069c089c5cd0c92189a059c6d918f205ac2e686c508ee1a4a04dcc79046a0da2025c1d323810006000801f013602cc355815f00962ecc5d78f0b1d46056c6058c330252049c1488305046e3ab4134873f23d619ba025c0c5022619ac78b815b1816232c6198129024e0a44182823700961ac42588a1307061b5c20e8535091611441218ba682bf108401b856902be06142e781f1119a076e911911c820b00ec9158f9c8167007c000809b016600ec0828efb1e1648ac787856511963b82082c50503b6056c27c803b0252049c619813d034e0a44465804b020a23041e4819107ae035406980a301ae1b5c02180931c0d041676e922b1dcd012e18284f91d520f2c0c880d50cd6012c08241db8a0a05760ad84f902520f2c3358127186604f408982df040e07dc30f82910b7e170437f84d119d102ce00f8001013600ec059815d03b6056c4659273221648ac89041dba2ea48ac8d5415f9ff2056c46592731f9d0576000801f013602cc35584f902260574335885303be0b6c0af815b1866302c939820503ea09f41608749128e1d320afc0010076057c0e9d22b2305057e00091c082bb02cc01d815d02b649cc465815f24563f2a0aec03b1fd648ac80240b38fe20bbc213820912163fe204dc09b03a602cc0c2919f18661ec40fe815c81673fdc3358ff0813700ec04d8ef91e0648ac0ad8f051136232c76f409b807602cc0ed80f3013648ac8b68a6d22e5026e8ce88cb0135076e01d8fe724563fd2059c2ef23fa3fcc142919e8003007c00081db016607cc01d8b591d5a07e678781cf1e2107ce062803b16b207cc25886b123ae1b5c1c18ef30916090a0f9c4f900762d648f78eae83b702cc0e9c0571e0102ce0e98569084200dc01d8b59016644847fe922303e2173a059c6d301663ffa0e9c03b16b2074c33591a50da63fda0e9cff10da64652000c03b03a6007c00081db03e6224477d8ea11d5612cc77f41f383e6094c7778d7b09f2276419141f39df635f477580350eb5074e00f80010076224401d8b5903a61fc41d041db818a076c77d80f90b5248fc78641db818a00ec5ac889103a745e47f4820903e500060ed80011dda094c77c400183b607e400086ef00762d640e98253229107e60ed803b16b207e41298ddd1fce45c41da80f304121fdc60041f99ba644d47ec9149064603cc104898e83b703148b680f90b5248fc8c941d39bba1bbc396917082bf0c747e8415d9f9a061488d403783fa00dc0cd80cd0795055e2a78506827f06cc8d840eb800a0b4404f40bb8cd637b2059c209084220642bf91fc81374464037919c812b19ac8d2408b8cd6446a042c13702b2185202bc66b1e0d015622a859b02d61b6416482d305c500a622a9176803f00a402b801f203100a602a802900ae04dc042903d011640cc04a83a71c6d02560d8897920ae1c6435d90528117047c1d3809a810b00a402b8055010a40cc0458e37039215ec04a9049045e3694059875d1042414a059ce371b4a01f41db8fa5003a054c8f59058812b07640d68b150e3e415c8298da503fe12d2045c1b10076480c35d905716b2414a042c02900ae3e94320905880ab00a402b8eb5010a015481e80f50fb6415202ac085011641240fe80550e6a415c8298b070a1e4152045c1d920ae00ec177889120a5021681988cb1f4a00ec8298b590dba415a02bc057066a007c32b4055946a10b40d981ff146a00dc93982ef23fa06bc1838157194611ec02a405780ae007c0594057810a022c08f801f026e026c02b803b0a4a0c242bb866b1182480c831871920bd015e09b80850116047c04d80568117007c2bb801f011603140d892031182410c396903e8117007c062902f208a19047d14085803e15dc00f8137010a025402b40858362230490184f31d721cb475b4057803e03fa01bc1fd00ad007e01b8029010a022c84083a7005202140459081003e0d9c01b81371c86) (ReplayFast.packedGroup 6 0xf4c1ea8c7d1546115a03bc19300ee42047d49015070a41fc0f387d31d81079e05481e721160b4c00f84c920cd01de054804b00ee1b9410582e705b6425c763890b03e2488c414898085b70b9c509420b80ee1b9402580a905b60bb483490a50cd2082c4da42eda12e086c911882923dd0b6e03b86e5070a1d6203bc04b01520b6c03b8ec7085a0b4203bc2bd074e0bb403b906903e226d485242db85b600ec054810507f6174c14a42db81520af41d382db05db086c03b42eb8a9e180428442e7883e10b476240a981520b9c0548387018a3eb485280c50972073c3cd8081212d0b9e84382e3818a428a170c0c50b790b7e1c5837085b719ac14a801f20d90b5623e8ec6845b002c85440a98152428c11680a984da02a2168ca11214902a6054909701521d62162c49f094207441a586a2858316841b184970b010a7632587c6832708b485140a9832600ec14e80a90b210a76335829c857b091c07a429d8076428c8398fad0b220df450884170e0e0f4485080db0989064e14e90b7214a05dc7da80591426064c35842ad855a19a433590a6855b42dc14ec66d21490a46014829d087e0a4214ec291003e0a56335866d216d0a46834801f0b790a06216836e80ef06840d2870900ee157213ec66d2129095684a86692125092e20b823780d60baa0c9c383082e090c0c983d4843f19b487d4215a1da19a4877420f8a3e3a1205dc49b017507ce871866b21bd021e1d2849f04d611e4043834304aa2bc42f24183830606920edc66b1ca9074e297849f01861b640e8837b0a9a07ca0e2c5ad04b506e60058001213d06d664181530a3a176a072c0e505ed06be294852d0371026e04d8002832338b46b68e271c4a27bc7174187857e481a047c215011e176a0afc95f0ab60e020aec1a70579026e195809a829716c403e8129050d02960528695014d051e028869c8253105c54e4123826626e409a411584ca198a088c20f028d042e2d885ea820b0bd41b040bf8b1e02fa06dc18f0c19023e124808e818f0cf412540638076018a05ec69f0c9902ee2d883e881270fe43f240918a5a03a2000c1230001021608a80da80c3163c2ff4055857e1a6a01ac64b115d002e000800b003e00a63ac90968017000402580550016000400f802900c205a4062803b000200d4760922b0fe2421a030c169018a13e4335909313020d7c7604055800201842728061018a000428d80610016007c0b4803b0002007c1af8055006b00d43b54055807614d41eb836509421d74720805511d24242030c00b00023eb4014c03b000200a4846922b214a428c4da81ff0e4100a600090a5012247aa005c001010a002c000801f005236d46bb80c51b5e05a46cb835f0fe236c40928dba8053018401d8001003e00a43d084b321263b3c91581690fe242ca005c001001602167a280010369002e00580010a91002e000800b010a3eb40628fa8810b05840008085018a12cc844408590064202005c00b00c30004025c4e51f59002e01480af02c216d409b8187003e05a427c84b513be002c0f8838300d601840328a83017a1a3c421402982c200048f590a480471a2c73e40018126012c00086ab018e008c014815b0d76302c619812923d606bc0d4827b04fa0a040f8826504c60b3c2ae806b1f261ddc042831100162cfc5a1874e801702bc005408596ee2dec3a740298046024c063804b0052000473e80bb02a60214060c79d00fa030415382ad0666098c08885f08047007c0b480c7009600a401188c1036246447c691e323ca0f5c02a91a8818f024c02580290d5604140ad88cb114a3d9465886bb02520b7c133813b181647ac11b80c6820b076c0f881c4818f0a0436540bba3d646b2049c04b005200040498ff91e52056c09d8c0b060a09ec09382370252099c134826503e2232c35582631f9e301460482cf11821d342ae8e2b0efa01f423f8d9c8127012c0148fe91ff2056c01d922b1ffa23742b28fce811b2f9436c865912d1012e00f8169011a031c02580bb005219ac4658092811b007c0b4804b018e02ec0628029000219ac0498105011a0d7c88441058cd603141af8f7681430e0c3584093818a0d7c8ae404b8142031c05d801f009605a40ad84f9020a04a41328c0b04f6098c15b80d301aa024c05186d6820b19ac0ae81051375012e05d8029003e05a401d866b009613e433580c5007614d41e583d7082e45741b2848b0dae12940a58381093a042c44d414ba21a480c43681a702d645fa085c66b007605640858534818f031c01488cb0f2d031e05d802900021e5c33580c709f23f540ad83cb082e049c61981f1032248040344125807648aa05dc125119602ea092c0bb02b6000400f812502960a540e98169011b12c40ad8c330d76284c09481f10322105c03480f1019e0234053414b803e02ec0ad8125052a052c0af815b096600ec88d88c1113627bc8b9922b13be39dc2ec91a082bf02ec0ad803b003e30cc09481f104ca19ac605827b04c60b3c0af8dc91bba226c9158dea82bf000400f85f12236230473c414b818a00ec00f90ff226a48ac44d9148824b3c9c8f58f8a817700a400f80ba82172c046fe40bb8cd6467a04ac8750d71024603a88d1077100a60508029003e000404a80bb02d20244396810b04da44847c88125236206cc8f28a5b024e3a040a5815314e9))))) (q (q (q (ReplayFast.packedGroup 6 0xd61d3865f006a12e407340ef9f1e415406c8e7e81cf0b14121838306e100d67948fa51ff63ff47fc8e2b01b200d205dc0ef01ce02443644093801202ec04980ed028e03741bb80c50cd644fc12384550daa0adc3a28e72828f024c1bb80bb012619ac00480c5028e00ec26091872316412c7c0913f230606cc32589ef1bc6100c0a4917309f2052c24181510d32055c1b28af50d1e1cda0abc4a1097905460f48e7313f6036404888ae829700ec4fc8afd03d249a40ab8736829300ec2c883a700b207a416289f913ee193c24089fa828f16ac2f59186812700ec91880c5012605243359109048e051a0a4c0930176085c0a380c5007616443fd866b225644248988fd5225e192c1d38059096207a472f865f037e27e20a3c66b01ef44c488d897f1fa9024e06280bb0012024c06e866b01ee05a40a3814902a20d7c50984170daa08dc73c41499fee403420f89d3009103de06282bd03be3f8c5098003082e122c34b4093818a02ec004821701ee05a404981478cd6052a049c66b028e06cc0a484b106be467c04991a482a319ac7ce897f1f1503de33580c5007600242c880f706da45747f19163142606cc20b84c507a103de1d3805903d203dc2588a130d62105c1c183d5048613ac17d40f78cbe19ac804900d200e03dc0d982c50c96193c4fb848513f5052e1b68fe312fe452a0a4c2351fed051e8e291a312fe402207bd00713de3682072c1b30bf502ee38b80770b5e05da05ac64b0366049c0958199147617d4311816302ca09a415d83e307b61b9c16e875681270dc41c186f31475023e00186d903ca0742040c5eb22a20f845c040638b5e4832022c42500110046049865d087500260048011065a089c10d84c9034209840d38c17029100660c6917c802300242db817d001202ec11382510dca004400c80b50b62057c36d84fd036a147c0a581510cd246dc1958f9280330044004831a802305f400480630176089c12886e5041603e469e8d4123320cf47ca9001236a00646fc80112375006604785b100fa08941438019089603941d48321028e0d1a008c5b1008e02bc008808113b6029c13d827f05060e641ee83d9008a03dc4d7839504d206a43ab420b816a16c48ab91431fb63dcc44782bf060e398c0a58151041637540f880af2472098442b425182fa16c44bb420ba2ae201481e417d81da23d4004817500c605f43728711041646e48ca84fd04a20c9a105c18d002e1b6a0c6d199062240020bec00902ea05f414482bf0ba21d143348e832366194c1ff84eb041505f6004803b22fa455c39a9241235d018e47a800902fa018c05d8253007611a42d8808f0dca06340f88227100a3e548008df9235e27bc0b386a7236a3a1424c830a844f095c851417d85e20c2411385af13ea09ec130800711ea130400486e502fa0afc18b8a8923663fec0559176862f02d48468fad10fa429425c8a8e82fb00240be90a68613002417886e5061244948859121002e4452184c00902ea0bc4372803b06121c142e8831706823ff48db84b9064e17641b84341857e0c6c3a280171cea465c31d830a863719a47ff43178cd246ca184d17d233206548dc42f191ea0a240048247062e05d40be8669140606cc8d9417da2fa40048da81b3032e049c0f8815302fa0c6a12ec4fd04a31ce40d2c3d70415065620f88de815316bc003400984ba19b400480630176094c054803b08d216c40af8151016a1b9418684f90a3202f433582db1c0a02bc43588690c360f2a086c2572169018e2d88441032a018c3fc84d915c5002606282ab0cda0434336800901db16bc18c40e986be02f2004c009061a1b94074835f201d03a64bf80bc801300ec074821b0f6a06940d0855d137a098412f8251013e05244f182a901da00245fd82f10cfd03a6074825d8cda031412e4237836203643538237005903a633680e884170afc501850d01a503a617c80e9007619e41c1866b0d624042074c24703d20c5c105866b051223d426083091d2e40447d081b309621ac406c88ab070603a41fb8a82862f089c2d789f5088e01a448b8316821b19ac8c740ed843615741d68751021a03b219ed125036a3a12199c66b1d2d05d603b908c803305d400c42a985660aa40a4432b9bee02bc40283cb0c4221aa193c3071d010c7633691a6863746ec055c4b91422293c055431380d6003a188d1b9039e46ea186c66b234d0c268308e8f225e471c183c1b114050c1638882f98cd619b48c742f79bf219a46fb42f5a35a1cf46fb42ed9ff63fe47e789ef1b390b9e33491b885c319a46fc42db8cd619b48e44075871601d212bc61904aa0ab4170825721020b6c83481b90b5248fc14fc0f92141020650d8011815e129425b84ab245e0c8420b8383078e0a7c00883dd07c20f64040425784ae0b8616d8619055a0954170906904a606e2170c619055a0b6c90682550b520b82171c5750b0612fc1cf42e18cd641b400590aa85b7186412a82d18076491a12bc0c50a35018e2208073015a018a12ac07704831c5c846420b80ee0952086c5750219014620781e90862279a00cc01900a2027a054c5b10846095c566407380760e94534809d00e5020612089a080ef01dc1718077015203147d68081212e107c168408185c20314169801f010241a41c484c905023b1a0ebc1d707fe2fec1ae899c83cf) (ReplayFast.packedGroup 6 0x10844e4802b078d05460a880b51fe1054628586e48297372c8909115223a27240158b808293044c787826d1e01044e07b81130292465435991b6829310b40a4401180ae011c013801102ae0af4013804700ae004407b8625085a23d40a4ca110a8e46ca0a2d1b30cd246d2072c0e502274484204912281cb142c3d391b0802307b407286d9002103960f680e51e1a35fc0bc8ee081cb07b407280f783923f3a072c0f7097246dc072912281ef1f341b88df5072246aa073c0810dc9024e1698454810302f40368071a32a10248cb406d8842054450891ba80af011c01381c302ae07b40a5864d0ec60bd439e82e0808f018c036802700e20204023805681030204023866b028a0c72040c0470102009433580f7028a469436a82030d4e39e2040c0470cd6039c07b40478102083401280830526020401288d7067207a43358ebb1e3e3c5c78d8e170c96011c75340818226024c040869e812719ac0494113804a0a4c041866b03d2009446b83670982044c8068fd520120a74803411389621ac43e6913123823a4c0d88c830b7627e202bc0570cd63c7c4bf8eb080e3009c0e1820d0d3e1f4c16d406d80c601c4013806d0cd6044c78f86cf1e0d044e07b811301ba039e0a280e6822705148d2919f022637b20a2c5690dc9039e8d28547234501b603880270cd601b46c182bd1dd23c6c4f781ed1e2d01b60f6806c81cb080c216850f06de46f41c88dfe80db0af403640819426105c383406d80da0204049c2db012623d2040c3350322401c0408da080db12c403687cd05b501b625883350f9a051470191c520c601b4749407181da07b401380e50cd60d9c0a484b114261ac407380710722360a072c1c3057a19ac3368e0502ea470c07291c6846b3bec8bc804512910226335866d1c09009e04484f70112009a112c20d02ad086e3348f12841b19ac3368f22804f009c363408985a20224182420b8cd245f2088c2ab0ecd024e3368547238d0226076809301120b4489a913d226e109c89a84a702d102260138111041645e48b680b50111082e105866b22e602d48c5420b8cd645cc8c58abb230d04462d0820b221604442c8420b8b421644088837683933ff42a38ffa8127024c0ec80630415024e10b809307861b64008820a8127072404982d104171a2489b4093a41a0cd42d88413012619ac5299178812739cc8c38093231507260e181c905a243f20e4c1c3241a16c4888866b2215004621d84710021070e18c811185a6044491141b585ae0eba0d4c5ab236e2bec8d6418d88420f2c243881882fb15e406d911e82f327bc7854175a2d60a4c74b41679e322c1c78e408187220202036c06d037e29620afc6d508e9055e78986691e2102060b3808082a3108454e414b9f2236440898f8c81cf2064073414986ce401c6d086750a2105167cc8f9d1b2a044e216851081cf1f348d240e5837e272205ac4270406044c0d38a528127080c1944089a2f2151c8bb40838bba1b64008408180da003a028cefb018a3baa022c7af1df500d633590b08043095c859400985a20024010821b24450086076803501260084890910b1f9e037488e912309720114123826d222901163cd9100804300d401080090076037422a80030db20adc12f867f09c21aa455982a88043002401a80dd008a014406e80030db213b42a584a304be09c42b980b30d8a008437b862b0f21014600184ed0a96128c271825f04e621d44a280b2806b03b40498175006a4484885911f00a2445420f826d06de44045c0835323bd01467e7911f007600242c885ab0ff6448c88e84b900a244043cc8ac910f2372c1eb82fd1cb501461d380590af2197c0a44035812605d401a917722f206cc041916d010244dc1ef808922ea192c4f7812706aa377c0a98383080628cc0284081812600d48bb81751ef606cc0049179007602248ba864b13de377c20185eb01021a640ab812b032e09944f681f105520b02044c5ab0bd5020e049803502ea3dec8bb81b322f200ec00485910b5645d432589ef1bbe100c04081c9074e01f42bd91370eba0f5c093820502a61a42040d0491cda07a4023c0bb011100d60498175001200d43728083010202d40239193236245448d4841f23f1011e02381370366485c3178199032e049c13282b705720aec11c829704c609ec554898b0d9a1d342fa81450be6083430f8a10816b3fc47fd8ff903863f6a040c5ab0bd6464c8d891510c3a02046f98e7f02f20302041c09302ea00d40738083236e09b48cb4083806a00240728083232646c40e78ffa81071b9400480b50972020a0a3c1570129020e0d9862f06e209941c181972492090c54181f10a5e0254041855c816b3ca47f88ffd1ff23024602841f0169039617684b906e20e0c54183d701ca464c13691b081cb06cc317819901ca099415b87ea81df2aa413140e78b56039c2f591b281cf039c2f59193039e46c2073c03b1fe206547fe4035807600242c885ab0ff600d407391ad0e6a4552073c00901ce12e40a384030296036c0f480bb029203bc455414b89722784438414983d202ec4fc88ab0292192c82b8f9101b23a020a4cf8d20a6036473e4147828e37cc51791a8828f1d4c39a82df1be1039e7fd8ff905da3f6c1c4888506aa38ac1eb82fc806b0e9c02c80db03d2197c05d80351f2641642f980891d05)) (q (ReplayFast.packedGroup 6 0x18c05bc137052102d6223887080ab04840e681c702360fdc1f885a301d609dc56b82b30d06127c0e8811d0d45001609081cd02360fdc1f8805515b210cc00240558242046c1f88883016a07341fb85a30b22052413b899b086601540e880be800b169c0028443061e047205ac121039a046c1f885a300f210cc02a80a983a202a2036c41f03fe01b2051c39102c2144425a824b001d01e60bd8ad680630f94018406d86de07dc09d403381b20f248f1802f09de06ac05b4031836e28d41a48329033207ec4ae85f7006600c4174807905861d2c38a406381ba018c033c27500ce0af4276406784ea1b642ef800312aa115416782c900ce01b40b583f50bcd019e93d82b30451018e06e806701ba028c27380ef016a018c21c911f01f24402031c13701ba028c07780b509ce484c13a85b3037603fc03180c5023103fe06e80a301de02d427391230bce165403140ef89ce0374051813701d2018c2f38153087223da05ac275066a491493d80b5072603ba074c72d04ea0cd4922927b01aa05ec09840d58b4a491493d812306762c4a051c0dd0146019e16984350b4648dc911831500ce117c2f340a38146166406e813704ea179c56c814c8147037409b85a304ea052c0a780a301d2179c09a813103820b3c91b848d054610e44cd899115e2051c00a803906b6006a00ac03f002a0d82051c14f0296022c0a5814f0b4609d409b85e70246054c15982a5132248dc24582b701fe13e409e866b091203540518fd4829f052c89185e70b2a3f3a0a5c0dd04ea168c09b814b01d2179c0a6c13502a604c420881c08297179c13a85a3026e048c15282a082632c4c127833117b9037609b80dd0b4609d42c88299021709d42d1810b0bce04d42e580e28217042c13a85a30bce04c409a410b84ea0a642d180e9026a0734071810b0d5105262d1924524f604c609182b301c504668808f5f1b8e12cc884411386620cec14786f8821715ec27086e3031104264da91ba81ef455c81e888f030d03a61378a2081cf05740cc40e581d20a2206ec4e711e902e63368332816b4914127927a81674504402903881530d941b183b30959018e0318fc8811f0fc41624083857e13f49034081880a0d1203fc3e5103600cc20c921d0bf21bf45ae837480f71bb4023406d881a081a033c1c7026209240cf4063818a3f3a02fc1ff12550016002864680af05640074055888600143224011a0d200260048010809f019c02740538b1e0aba023cce108d500ae16a80110056011c834908d044e16b40298591001623e2029c5bd008f004421f802b0e2e0a54022c3190b5a095c29f822c8057004403b804520d216f400f81b90e3200ac0dc8b0700ed0116008843f031a0a5400f87588057420484b86672141004607680110326004412b40258aea1052008c02500223ab40768011004a0b4477d805703f23c02008c011008a00947ff401181da0114015802500ae00448cb86e5084203cc2e783cb09de13d43338a2500a60f841ec823b023247e41b98725095201ec248870f0eea1bec3118d34808b03b402b8025005601147f8801102ee0bfc2d583891ff10116012802b00ae01b2015c025008a45ec01280450056011c10e91230216018a022c025008a14840128055008a082a02ac07f008a009402b801100be1b942d88671043a15b402a8be52369017e03f8045004a015c04086e500aa017c8dc4081804a16c402b80110dca19c44ed83e10ada02042138669121646d42a08e84810346e48d88e810ad61a6a03fc045004a015c36d4045804a01141688fe8808b03b402b802500fe0114040803b0dca491c11a404585a21b9402280b88103015c012801100fe442c2d883c30ce2447a03fc2d122d901c63368f0880c72f948d9405781da009402b8f11004a015c1688efb00223ab425c83710712085c78540578056015c01280110e6a085c7fc4057804a0044015805700c646dc285905880c7015c8db842d224641643da890b045e07c40d48df7137a053202bc4b90812415c330837104f60e241c58df5029e46aa015c0250056015c023831880af00ec334924722f9011e2d8917a8057009401582170076491c8bc892f14a6151c15b81a7016645da015c1c305a2442a013c66d2225009606280118022009c0128eef22aa00ac0769152805710b45088fda804b004436080ed004e00441b6842d03be0dca008c027008e004403180a900563c44012806300ae00ac7808f0f039e3ab202bcf110106086a015c063015201c4073802b00e2018c02b8fcf1fe202d47fe405780c601c42ce805680e303d4031c063005601c478780250c22235c1b38f1100fe08cc780841f1d5a0d9c25c84c115b501fe7708f0d03663c3c3088ead1e220d9c25c84c113f20a4c0f440718056044c015807f00e2039407b4071804a00ac03f88d7052605f40f4807101ed01fe82b90330a8e4152038c367098203cc095826524920424490891d097217ca015c21d005603d42ee86e500e202040ab407185a6023a036c409097220648ca402b8386055c10e81c300560094149807f020a0f5c05e806d0be646cc0de8e8280db10241734057954e01c2015c02b0dc900460318010805702f403686da8023011c0138057002200ac0ab80e70057052406e802b1afe3b84785815f139100ae0a480dd029605448ca8df52356) (q (ReplayFast.packedGroup 6 0x46402b80350986096c2d680010cda19ac10682db05de470a01ac2530cda015c03281a7036600d420386310546010a01ac001006a01bc8df40578076015c1d2809514d1015e000866d00ca06cc02b82db113605640444057800216b418f844d000e0e0c143806b00ae3802032c00114b6022202dc023004200c407f811900b6017e00080b280b7130c336866b000223048e140318046008402d805f0062000408883a5061600040a2886d0c49017e00081110062130c032805f016e13cc785405f80be056c35380a280cb000403180730c8601940d8820e80cb00049018199057e46e202dc023004200c4000811100460084000806300b60194056825300fe190a032c0710105016e01180210002018c02d80ad0c8603742b280d680b701c46b789791be900c602d85ad03b2000403186430062096c8ab9143229e04a4191403180620fb42d6815b04b649cc777405b8b5a016c03280b51dde1f6c05c40b5816a16b400080070cee051205ac2531be1019602d85ad00ca02d40378eee816b0004003806f0cee00d2032cd7f0fb602d202dc00100b60444293887b0181016e18f871309b211342da815b0182250c02d806481830c7c1c1844d0b5a0a1c035800f000e18cc09340b997ca4542018c0310002071408840b79cc6130c73e40b58b5a2f946f940318062020c0ac868b014749cc707408380020bda018c31f00621ab41d28e631182453a018c03100e3000434580b28063076400080631ade37e41838642804300c4038866b00c6008203bc063021901c601880c5004600c4031866b0b5a4834844403180c6089c01180630b5a00c48408be5053d00c6031802b063e0e8c014c1b90559008e011802900020c12014c0630481008e0058029004601c4062803b0062018c00f8289017a1d8c396805f0c4a1b4c75a88051e2501c60058023005201c403b81590716296c1a7813d034e099413d82630626250203bc063003e031403b80b5051202f431281ff0ac6042203fd1ab0ac646ba03bc063003e0bda038c00b0052018c011801f0076031401880710362480c51a80771406047475a4077a35e1cb48dc407180c6007c059402980c6008c1e080b68047008c01480e5004600a4036c0010db5008e014800100461c3400083e68047002c01480010046166c03680c5006203bc03b807104ba048480081fd0b9d01b62cd8001018a19ec01880ef00ee01c412e8df9235e01b458391b880e301c4742407783620f848f140718cd2020c74140318712056c23385c306ae099427840238002008c01880c5024207f4210850f006e415201acf0d0cda3c72011c0630062031401186e504ba04ea018c00100c6031406d80a30256066450181272406099c13482bb236a34f4742815b02aa01fa011c001051209748da8351004618f41c189fc8053002c01481f500c60ab2014c063005200d485040298062018c01440318016018c03b803108ca1cb40dc403180c600c44ea85bc80630e747a2400b801600c40318119005500c6018800b00e207f4031802b00020c0c35380b38172083a038c06300560004112403180c6002c01580010062223c07b83cd03fa02cc000866d13024532018c063001600ac01880d300c603ac015403180c600ac000803109b601c40fe86a7024628d4939819b0366056c15f830d0181048e7148e750b0a39ea018c03b154e018c0158001006204843368ebd06be3aca090cf1304ba3ad2018c0311d363a8c1af8e988063018c015826d00020484335866d0062386479088c102cd00c6031802b0366296c0188e1682433c4c70783071d6903068c89193160e0c2c8ca8383050101c60388f008017002c0608121226e3f6c05591548243000415540f7911e455c8a18f7301ee40f439c81a51cc5030601d80c1057a048409b81230cda00048c4886d2319048e000812f0d6a111c2098122826f048406082bd000200ec098866b026e19b4000813f201e21b4805413f800200ec3588a130706105c33c813f036208dc9018f9e827f000474a886d1d2104de09786b5088e1dcc2a9806903e21a9c4028e968263000414441218182048415e80010076018c0988137027700048dc886d236904de5018563027d04c609786b5088e036c091c773032e154c0f88068824300042f6411d9f4a02ac82c40c18182034c075c00105f1034e000916d209245f4183825d1cd9030606080d301cb19ac000831c81a7000407240c180c6030437280d301bb00048ca85632331034e000803b01a6065406bc25d2371034e01d88df032a105c7c882371d0103060608ff10156465a060c03b0046034c46f84170182213c8fa40d3800200ec46f84170146034c74282371f29034e33482bf0e8a3a0a051ce37118203ba011c00101a6008c58380a304ba37e433b91b48147000403180eb01b6296a011c001004609746fc80a3235d034e7998fa501de241c6d24023800203ac05180228017018c12a80d300c64204335800b09d1034e06e811c807b00f406b80d2823b018c12a811d211a19ac005827c823b018c3508255023a19ac090800b8076018c0058b5921550486336909d06be3eda08ec06304aa00ec08e806316b206e208ec0630b79046600082ab00021d9a07fc0010cd619b4702868b1d2d03be14d905281d735bc6f38d911bf2020c6d240ab850a2a8405540dd8782) (ReplayFast.packedGroup 6 0x13b4179824480cb40a48f18f52808301ec010802321da019c0328dc1007601d418584070ed60e0c02090d880eb01ec010802321da019c00890cd007619a487786d903ea14ec08a84ec80cb3d4c00890291f7e00ec05b8065219a1cec873889100ea4362032c2bd0616101c0f9825d00ca43ba05bcf531ca2023406c82bf016d019e876866900cd02de87784c7007d01ee00481eb004609d42f3895b00aa062c150800880ab00242f3816d007609d409a8a0b03d607bc02a809f02720e4c24686f88047008485e8009004644047b28021217a00240f5911d1f9e09d42f3895b02a6200c6e5402180f60084031821280f7008403d40b588a619548fa8107018e08aa054c0d10d7a033a012c1e705d60f443a385290049001e002800680cb019405440b18cd643da054c59d241a01242e3897281470f4420b8367022e0dca033c06721dd025e7a991e3034e08fa03ed0cd01460d6201fc0af012d00561eb83eb07c243a40f986d90dc200f2007c3d70b460d841c1896304ea179c92281530a6600fc00a806b00fa003c6e040a3898e085204cc66921de024c07c90e8811b002400887451ca102263368e56810b011c22b406f8006012491e806e8107247c02f407f8342068c34380c7058e24c4118401d90ee06cc19b401b803a0ac400d407b800223d203cc2a7054a1e72014c1eb0b46282c4cd80290cfe492411e4071851a48da037c40103a50196005920c80bf019476a405b82e204ca02ac59f026604d40f0816e80a705cc004404f809a02640ea8182809b068406581a2808f002c2c8404384ae41aa019c00b0631008e50585a504ea179c0f58023249205bc4cd845c804709d492281a712b6179c2f081eb141616944cd80291322177c0f180230532127c17285ef0316491c2c882d9246e050c1de82b70ace037c0cc804e80531694019402394160674480924504f205ba005c00500c600a402183510b5a008c023800b01c1011e0028063004600ac64782d30559008e02380230009011e014866d0b4e00a40028001005b19ac8e14005805219ac038802d15820f5c023804306fa00142d78e55037e3d6c8f1902a805b16bc026802d1eb501360028029008e010c038866b06fa16bc2c78e55037e04141eb91e30de1011e2d78047005219ac8794005800a16bc21f8028808f014c0268029008616bc00184a10db2127c023807b06d2140c02b405380be01340028029008616bc1e080530cd6395400184a10db2127c7ad804703ca05a415b84f9240d014e185858f080e0d9426f83830b5a169c2d7866b011a05ac4b981dd077a09348fa82ff1dad013601485af043e00b63358028800b00b402d806f008601342d3858f000a0d8c1b283b307ee0fe402940058086163c03f849f000a12b41e840058086001413a9244800b15d402185a700f2266c2c7807f0b5e0eec02682bd000a038c441827924ee19142a883d4809b010c03780710b1e01342d7805501d101fe21b8443015101c6016805b80b600a2037c05f005216b42d385af0cd643c46e28117145d01963358ed680bf16bc2d6805d005101361fc877f0c5206d428086df0bc60f3a016c043005216b42d7802c8067038c922402d8cd64374815835f11f500a62d78029006642f4016801121da19a487785e7086a0b4c91192370442113a019c5a70b5e00a401680110b5a010c0c7858f21ce436408b8a2f06e237041c18361102a127c13a85e7117a09ac9228039099500b62d78029191a32242d390e70b5a4364021858f005a437c02690bd154e3b5408b837107060e3c1c683911b820d841eb902906e610747a9869900663942026c0290b5e00b486f85ad21b2045c02690ef00be206476a405f8446488a026c0290b5e1942016c5af0052010c1be8e510b1e3d4c01690bd0bfa3d4c07a90e9020a06fc1eb91e3205100b62d7802900860df472885a721ce16b402f90d91daa06c4641816302ca323487680f521d23efc08b850f14220dc4100842b083601341c79029010a00b202fc0290b5e010c1be8e51088e08dc814402980c6169c01491ad214a00843d891228053018c2d380290002169c3b1815b000219a48f590008087010c031805f00ca0464840406580be010c03180618cd60464844405f8086169c062805f00021d8c021805f004700042d680230f6223d202fc0c50086018c2d380288087010c2d78325018a010a02ec66b21b9016e2d780578cd6438a021c5af219a16bc2d690d90b4e439c1c48041822e0dc201ec60307a500de1e883d30a9e018201acbfb07fe2a4c4ce81d700fa0172018c66b21f5008601880c5004200c40008023007a00d40ec803b00ae0ffc3298a930162153c020850904b21ea201ac03d006a0084000802300c6190c021812501ba016c03780370a7a01fa02dcf0f0ac63c4a021c03b008609743c08f00807b00d4010805f000206c451a8156806b00c40628023006a00840188001007a076460d805781f246c482a8563236900f601180350042015c000806307da190c06e803d237240040ff8108807b01f427e82bf0079015e031803b0c86010c334825d232d010e0008df902b248ac44d91b8806b00c406280310046008401a805f0362010c4bb4035804600840008063006a06c402186430e8a082415f9198808700042d692030c4900d602f802080630084011803100b6)))) (q (q (ReplayFast.packedGroup 6 0xec07d80230049002e0058590800b000c00b8009000e00ec0088303219a001487480f921b200541eb80330b2243ac4f88dc10032017c08b87cc80330ff41eb88710d1e0d2c10289e910ea0c0405f4015802e000c008800700120c0c866800521d203e405190d8800b00d40028be48023001c00480190022000c00b803b1ca2009c87482bd219a00a41eb83d117ca005430b860f034e072c09582b5256500a60038009002e009c87482bd00f9009e00480071ca200640088f53001a06fc8f180170012001c01d83d707d60f441e990cd01be153c1b0821106c900660018017001a0024003803b02821a048748e51012e0f5c1f58072802f001c004801700c6000c0a090e903e6003401d80190d02394200cc06307ca025a00bc033000e005c0f980090022000c01d90eb003243b404c90cd04a6439c01383a50ed629a41eb80fd00be025403386690dd643ba013c7650cd2049c3c490ee8033001c00b81f30012436420f8a1121d9005e0048033044e009c036800900021c44000800d0052005c0048018805300340008009237213f44c08f0f015646da013c0090066089c0008003003a00863d88762803b094c2d4800917ca00040a280f90221003600480072052018c09890188013001c0628009003a00840069025004e1b92006c021003a00240628007001a0c94013c00305a61de400382bd066a044c2f4400d8012001c02b8021018a00cc0018093064a0b4c00e80430cd63d6c87b90f323ca1fc40ed805f001a0b2c0c18dc500f2314a010c66d0041008e3428c650027097c00940218012001c018401d800600ec0038141001e042c2c8400f8bce000c18c922305a6032491b40098066018c336800904aa011403b400980020074336800f0012000c3d880330cd600b412982f905b60e148d3401d8cda002403182bd003e19ac8e3800900c6007c18180b3001e19b40048063003e00cc086803b0b2200dc1eb81bf23c61c32007c0630dca018c00f82888013018c0628060800f000c0048729141610d404f82cd051a08641f78263025a067a001c023000e000c004800f1f4e3ce413a81eb20be0314822803b00b604cc6d581530f42412c24c8052800f001c001800900aa0a341504007801e0314145800f000e007415e808a803b000c00482750051001e00380030012003c02a827500e249242eb8026800f003c00384f923de0efa003c0ed0007003c010803b0006001c81190bb003a07cc1c2803e803b0084003803b003a00fe02390c2803b001c0108041000642ec0078fb9096200ec3e686b10cda017c1c190c706c2023c12140078042007402e8021000e07cc01d8047001e00fc1c28fc2807f01041af800e800f00ec003859100ba0104007802111f60164509841707aa140c020800f03a20602003c041001e008400384eb09f6040c1e98f5d057a0c0c1eb90f51162395a003c0410042001c0248303007e3d7406c8e568093001c007806501b219b402e80211f8e012472b400780ba0104007802100d20af40f9866d070a001c87c406980ba003c010806903e601943368fc721ea01241a4808880cb00840f9806500b901a6020800f00420c0c044806f1eba01a47ab406f80ba0104007802100de3f1c0348fc080df0c0c01d84b1142619ac33684170d620f5431f848901a2116c04887730aa223fc247849307350176001802100ba003a034c1b714050196010800f00760e140238f588093003c020802103e615a4006805f001e00840f983850082012405086988093008401d80471b85002e00585b28007003c062802100060c9201fc66d001d000e0108003003b008c8154003803a094c0078021007619ac336800721f60204037809b000601241d2837b093e030a00ec00f00421814129803f001e008400e8f51217e430472580d900ca017c079885311d213ec0f990c7013a0764087865f218602ec239401d8076011c007802101620074032c03f001e0084335866d21e6395487d88e9023e07ca00ec253007e008401d805f00ca294c00e802b04ea0352032c76b010e29a201fc00f004218140078021007600fc02080ad074a29a412d81f3012a002c335902b21ee13e40414041801e03140108324807f003c0628021064a008405681f3001e008c020803f001a371201fc02100463d6a006c03b015e14d41eb836106ca0e0c245800d020200fa020c0212055008e335800f8042008c03d90291f7e3d4c876804121d2019403a8dc1015e01a407c90cd015a094c0f990e713de0044052800f01ce03341e44069a0523efc7a980af21da436408b8a11143605fc053841704f6017c07882a100d21724008407580ca01ec010804121d243b401190291f7e00ec03a90cd01f243645088417008e02d4875850b00bd01d6032807b004201d418181f280eb019403d8021008243a403a805f011a094c12d90e7001643ac205832e811b436408b881880eb00ec02390eb0d32051c1d290d9022e0daa032c02100f63944011807b0042010487481b71ea640a48f1834900ca0f5c1f581f3002201ce08d90cc80cf01cc3b582e315ce29a2032c02300f6008402090e9036e3d4c814803b0d4e280c8f1834921de0f5c1f581f3008e43341e8833f08160d9424f834a808301ec0108023205200ec0338011008239440d8808d056e0afc877806507ae11540b58973057a) (ReplayFast.packedGroup 4 0x3e4c74180d90151004e031801f0e2100460058005001a00247779155030a007489b400b800a004400e8009002e00440ec80050076000c00583d701f2018c00f803d0afa0f4c29580148023002c0028003002e00240088063003e14c417b4011802e000c1eb83d3000a018c00f803d0afa0f442a7803b010a152c2958009002231941f5804f0289002e005800500c6005c00f800905ee00142988002801700140318017003e000c004803b00160f441e9803d0a9e15ec2be852b0026076407c84bf075600562c4860f0289004e00b8003000a018c00f800b007a152c1e9852b0afa0f442a7803b0d0a31940098084802315f42a7803b016606bc042400b802e002c1ff800500c6007c05980170016000c5f2801100660014031801f001a00241ac83550f62122c1c180150e2218943698225009e1a941388580802b00140068009000645d47c691ab01b2478c369802f034e3c2c035801b009900460028063002e007c00180090a7e0082005c351000a005c00480030076002c01985910046004400a9179003245d41778050804700140318017003e002407c814480170d44003803b06ce002c00ac00500c6005c00f800314ee001c1a6803300220ff403f8039002a138c2514015807619f463285cb0ed10046019800500c6005c00f800314ee)) (q (ReplayFast.packedGroup 2 0x2e01d801700160014031801f001200440d6800d07a600f49348766801b00140318017003e00241eb8711002e002c0028063003e00243b38017000a018c00f800d00120c0c009820f037e478c1f34013802e0af40028009015646ca008c017000a018c00f800d0012004418182530026089407981852376) (q (ReplayFast.packedGroup 1 0x1c002800f0c150026001804a800b000c0038fbf00c63eb2001c0030012005c00280630016089c2fe802a8017001403180090016005c001801f0041) (ReplayFast.packedGroup 0 0xa001c00080030179001e001800711f5001600480630006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34429 : (runProg 6 (evenMask 217) (s34429,get4 s34429 0) p34429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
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
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h73 h89 h117 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34429 := ⟨⟨⟨⟨⟨⟨Z141,Z4861,(R (R Z7382 u75 75) u105 105),Z141⟩,⟨Z1162,Z5504,Z1162,Z1162⟩,⟨Z1962,(R Z6260 u75 75),Z1962,Z1962⟩,⟨Z2774,Z6877,Z2774,Z2774⟩⟩,⟨⟨Z385,Z5065,(R Z7524 u105 105),Z385⟩,⟨Z1377,Z5723,Z1377,Z1377⟩,⟨Z2084,Z6414,Z2084,Z2084⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7018 u105 105),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z742,Z5183,(R Z7645 u105 105),Z742⟩,⟨(R u32 Z1575 32),Z5855,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,Z6598,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7145 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1035,Z5334,Z7783,Z1035⟩,⟨(R (R Z1817 u67 67) u97 97),Z6080,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),Z6744,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3828,(R (R Z7263 u74 74) u123 123),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4910,(R Z7410 u77 77),(R Z193 u66 66)⟩,⟨Z1189,Z5555,Z1189,Z1189⟩,⟨Z1990,(R Z6302 u77 77),Z1990,Z1990⟩,⟨Z2807,(R Z6912 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z522,Z5089,(R Z7547 u105 105),Z522⟩,⟨(R u32 Z1432 32),Z5756,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 Z2179 122),Z6454,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3078 u58 58),(R Z7044 u74 74),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5218,(R Z7669 u105 105),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z5922,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),(R Z6624 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3433,Z7169,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5389,Z7808,(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1846,Z6122,Z1846,Z1846⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R Z6777 u75 75) u123 123),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3875,(R (R Z7292 u74 74) u123 123),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4946,(R Z7448 u77 77),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1218 32),Z5584,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,(R (R Z6344 u77 77) u123 123),Z2016,Z2016⟩,⟨(R Z2835 u117 117),Z6950,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5116,Z7573,(R (R Z614 u74 74) u75 75)⟩,⟨(R Z1488 u25 25),Z5794,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R (R (R Z2239 u75 75) u105 105) u123 123),(R Z6485 u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123)⟩,⟨Z3147,Z7085,Z3147,Z3147⟩⟩,⟨⟨Z967,Z5260,Z7740,Z967⟩,⟨(R u96 Z1651 96),(R Z6002 u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),(R Z6651 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3542,(R Z7206 u74 74),Z3542,Z3542⟩⟩,⟨⟨Z1115,Z5422,(R Z7838 u123 123),Z1115⟩,⟨Z1871,(R Z6162 u123 123),Z1871,Z1871⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6811 u105 105),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4751,(R Z7327 u75 75),Z4751,Z4751⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5030,(R (R Z7481 u77 77) u123 123),(R (R Z347 u67 67) u69 69)⟩,⟨(R u89 (R u73 Z1292 73) 89),Z5692,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u48 Z2041 48),Z6380,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2888,Z6992,Z2888,Z2888⟩⟩,⟨⟨Z680,Z5148,Z7607,Z680⟩,⟨(R u32 Z1531 32),Z5827,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),(R Z6564 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u122 Z3201 122),(R Z7111 u105 105),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z999,Z5288,Z7759,Z999⟩,⟨(R (R Z1761 u66 66) u97 97),Z6046,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2456 48),(R Z6696 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3675,(R Z7229 u74 74),Z3675,Z3675⟩⟩,⟨⟨Z1139,Z5471,Z1139,Z1139⟩,⟨Z1931,(R Z6210 u74 74),Z1931,Z1931⟩,⟨Z2677,Z6851,Z2677,Z2677⟩,⟨Z4793,(R Z7358 u75 75),Z4793,Z4793⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4875,(R (R Z7390 u75 75) u123 123),Z161⟩,⟨Z1167,Z5526,Z1167,Z1167⟩,⟨Z1970,(R (R Z6267 u75 75) u105 105),Z1970,Z1970⟩,⟨Z2778,Z6887,Z2778,Z2778⟩⟩,⟨⟨Z404,Z5069,(R Z7529 u123 123),Z404⟩,⟨(R Z1383 u25 25),Z5731,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6421 u105 105),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u57 Z3000 57),Z7023,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5189,(R Z7650 u123 123),(R (R Z771 u75 75) u77 77)⟩,⟨(R u32 Z1580 32),Z5859,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6602 u105 105),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7151,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1039,Z5357,Z7790,Z1039⟩,⟨Z1821,Z6086,Z1821,Z1821⟩,⟨(R u112 Z2484 112),(R Z6751 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3832,(R Z7267 u74 74),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z263,Z4920,(R (R Z7416 u77 77) u105 105),Z263⟩,⟨Z1195,Z5562,Z1195,Z1195⟩,⟨Z1994,(R Z6314 u77 77),Z1994,Z1994⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6924 u75 75),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5095,Z7553,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1446 96),Z5765,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2198,Z6462,Z2198,Z2198⟩,⟨(R Z3103 u123 123),(R Z7056 u75 75),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5229,Z7674,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1633 32),Z5958,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),(R Z6630 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3439,(R (R (R Z7181 u74 74) u75 75) u105 105),Z3439,Z3439⟩⟩,⟨⟨Z1096,Z5395,(R Z7818 u105 105),Z1096⟩,⟨Z1853,Z6132,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z6788 u77 77),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3879,(R Z7310 u75 75),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z308,Z4971,(R (R Z7454 u77 77) u105 105),Z308⟩,⟨(R u96 Z1232 96),Z5638,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2020,Z6352,Z2020,Z2020⟩,⟨Z2840,(R Z6957 u123 123),Z2840,Z2840⟩⟩,⟨⟨Z622,Z5132,Z7588,Z622⟩,⟨(R u89 Z1499 89),Z5807,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2248 48),Z6534,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7089,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5264,Z7744,(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1655 96),Z6010,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z6660,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3589,(R Z7210 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z1124,Z5429,(R Z7851 u123 123),Z1124⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6174 u74 74) u77 77),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2662,Z6821,Z2662,Z2662⟩,⟨Z4758,(R Z7333 u75 75),Z4758,Z4758⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5047,(R Z7494 u105 105),(R (R Z352 u67 67) u69 69)⟩,⟨Z1324,Z5696,Z1324,Z1324⟩,⟨(R u48 Z2048 48),Z6388,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z6999 u123 123),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5152,(R Z7613 u105 105),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1535 32),Z5831,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z6572,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,(R Z7116 u123 123),Z3234,Z3234⟩⟩,⟨⟨Z1014,Z5294,Z7765,Z1014⟩,⟨Z1770,Z6054,Z1770,Z1770⟩,⟨(R u48 Z2466 48),(R Z6712 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3684,(R Z7233 u74 74),Z3684,Z3684⟩⟩,⟨⟨Z1144,Z5478,Z1144,Z1144⟩,⟨Z1941,(R Z6216 u74 74),Z1941,Z1941⟩,⟨Z2734,Z6857,Z2734,Z2734⟩,⟨Z4805,(R (R Z7363 u75 75) u105 105),Z4805,Z4805⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4883,(R (R Z7397 u75 75) u123 123),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1177,Z5540,Z1177,Z1177⟩,⟨Z1974,(R Z6278 u75 75),Z1974,Z1974⟩,⟨(R Z2782 u117 117),Z6895,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z475,Z5077,Z7534,Z475⟩,⟨(R u32 Z1414 32),Z5741,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2141,Z6426,Z2141,Z2141⟩,⟨Z3006,Z7030,Z3006,Z3006⟩⟩,⟨⟨Z777,Z5197,(R Z7658 u123 123),Z777⟩,⟨(R u96 Z1601 96),Z5869,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2348,Z6608,Z2348,Z2348⟩,⟨Z3337,(R (R Z7156 u105 105) u123 123),Z3337,Z3337⟩⟩,⟨⟨Z1044,Z5372,(R Z7797 u105 105),Z1044⟩,⟨Z1828,Z6100,Z1828,Z1828⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R Z6757 u74 74) u105 105),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨Z3859,(R (R Z7274 u74 74) u105 105),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4927,(R Z7426 u77 77),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1199,Z5568,Z1199,Z1199⟩,⟨Z1999,(R (R Z6322 u77 77) u105 105),Z1999,Z1999⟩,⟨Z2821,(R (R Z6930 u75 75) u123 123),Z2821,Z2821⟩⟩,⟨⟨Z568,Z5100,(R Z7559 u123 123),Z568⟩,⟨(R u96 Z1456 96),Z5775,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,(R Z6467 u105 105),Z2204,Z2204⟩,⟨Z3109,(R (R Z7066 u75 75) u123 123),Z3109,Z3109⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5242,(R Z7683 u123 123),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z5978,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),(R Z6636 u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3460,(R (R Z7188 u74 74) u77 77),Z3460,Z3460⟩⟩,⟨⟨Z1101,Z5406,(R Z7823 u105 105),Z1101⟩,⟨Z1858,(R Z6142 u105 105),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6797,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3883,(R Z7315 u75 75),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4998,(R (R Z7466 u77 77) u123 123),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1241 96),Z5658,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z6366,Z2025,Z2025⟩,⟨Z2864,(R Z6964 u105 105),Z2864,Z2864⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5139,Z7592,(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1507,Z5813,Z1507,Z1507⟩,⟨(R u48 Z2259 48),(R Z6544 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3180 u58 58),Z7094,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5269,(R Z7749 u105 105),(R (R Z988 u67 67) u81 81)⟩,⟨Z1712,Z6026,Z1712,Z1712⟩,⟨(R u112 Z2430 112),Z6672,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3616,(R Z7215 u74 74),Z3616,Z3616⟩⟩,⟨⟨Z1128,Z5453,Z1128,Z1128⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6186 u74 74),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2669,Z6839,Z2669,Z2669⟩,⟨Z4769,(R Z7337 u75 75),Z4769,Z4769⟩⟩⟩,⟨⟨⟨Z365,Z5057,Z7503,Z365⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5700,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u112 Z2064 112),(R Z6396 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z2984 122),Z7004,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z724,Z5159,(R Z7621 u123 123),Z724⟩,⟨(R u96 Z1549 96),Z5836,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,Z6580,Z2305,Z2305⟩,⟨(R Z3258 u123 123),Z7131,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z1018,Z5303,Z7772,Z1018⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6066,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2472 112),Z6725,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3758,(R Z7249 u74 74),Z3758,Z3758⟩⟩,⟨⟨Z1148,Z5484,Z1148,Z1148⟩,⟨Z1951,(R (R Z6227 u74 74) u123 123),Z1951,Z1951⟩,⟨Z2754,(R Z6863 u105 105),Z2754,Z2754⟩,⟨Z4817,(R (R Z7370 u75 75) u105 105),Z4817,Z4817⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4902,(R (R Z7404 u77 77) u105 105),(R (R Z188 u66 66) u67 67)⟩,⟨Z1185,Z5547,Z1185,Z1185⟩,⟨Z1978,(R Z6290 u75 75),Z1978,Z1978⟩,⟨Z2787,Z6900,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5082,Z7540,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1425 32),Z5745,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2154,Z6436,Z2154,Z2154⟩,⟨Z3052,(R (R Z7037 u74 74) u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5213,Z7663,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),Z5879,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z6616,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,Z7162,Z3395,Z3395⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5380,(R Z7802 u105 105),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1839,(R Z6112 u77 77),Z1839,Z1839⟩,⟨(R u113 Z2552 113),(R Z6769 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3863,(R (R Z7281 u74 74) u123 123),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z289,Z4932,(R Z7444 u77 77),Z289⟩,⟨(R u32 Z1206 32),Z5577,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,(R Z6330 u77 77),Z2007,Z2007⟩,⟨Z2831,(R Z6941 u77 77),Z2831,Z2831⟩⟩,⟨⟨Z591,Z5106,Z7568,Z591⟩,⟨Z1474,Z5786,Z1474,Z1474⟩,⟨Z2209,Z6474,Z2209,Z2209⟩,⟨(R u57 Z3118 57),(R Z7078 u77 77),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z941,Z5255,Z7735,Z941⟩,⟨(R u96 Z1647 96),Z5998,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),(R (R Z6646 u105 105) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3528,(R (R (R Z7200 u74 74) u77 77) u123 123),Z3528,Z3528⟩⟩,⟨⟨Z1108,Z5414,(R Z7829 u105 105),Z1108⟩,⟨Z1865,Z6148,Z1865,Z1865⟩,⟨Z2646,Z6801,Z2646,Z2646⟩,⟨Z4737,(R Z7320 u75 75),Z4737,Z4737⟩⟩⟩,⟨⟨⟨Z334,Z5015,(R (R (R Z7472 u77 77) u105 105) u123 123),Z334⟩,⟨(R u96 Z1247 96),Z5679,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2029,(R Z6374 u105 105),Z2029,Z2029⟩,⟨Z2869,Z6973,Z2869,Z2869⟩⟩,⟨⟨Z676,Z5144,(R Z7598 u105 105),Z676⟩,⟨(R u32 Z1521 32),Z5823,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),Z6552,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 Z3189 122),Z7106,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z992,Z5280,Z7754,Z992⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6040 u75 75),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2434 112),(R Z6684 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3620,(R Z7223 u74 74),Z3620,Z3620⟩⟩,⟨⟨Z1133,Z5462,Z1133,Z1133⟩,⟨Z1925,(R Z6202 u74 74),Z1925,Z1925⟩,⟨Z2673,Z6844,Z2673,Z2673⟩,⟨Z4778,(R Z7354 u75 75),Z4778,Z4778⟩⟩⟩,⟨⟨⟨Z378,Z5061,Z7508,Z378⟩,⟨(R u122 Z1351 122),Z5708,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2071 112),Z6404,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2990 122),(R Z7014 u123 123),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z738,Z5173,Z7629,Z738⟩,⟨(R u96 Z1560 96),Z5849,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2313,Z6588,Z2313,Z2313⟩,⟨Z3264,Z7137,Z3264,Z3264⟩⟩,⟨⟨Z1025,Z5309,(R Z7778 u105 105),Z1025⟩,⟨Z1808,(R Z6074 u105 105),Z1808,Z1808⟩,⟨(R u112 Z2476 112),Z6736,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3762,(R Z7257 u74 74),Z3762,Z3762⟩⟩,⟨⟨Z1158,Z5495,Z1158,Z1158⟩,⟨Z1956,(R Z6247 u75 75),Z1956,Z1956⟩,⟨(R (R Z2758 u53 53) u182 182),(R Z6868 u105 105),(R (R Z2758 u53 53) u182 182),(R (R Z2758 u53 53) u182 182)⟩,⟨Z4848,(R (R Z7377 u75 75) u105 105),Z4848,Z4848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4863,(R Z7383 u75 75),Z158⟩,⟨Z1164,Z5505,Z1164,Z1164⟩,⟨Z1966,(R Z6262 u75 75),Z1966,Z1966⟩,⟨Z2775,(R Z6879 u123 123),Z2775,Z2775⟩⟩,⟨⟨Z386,Z5066,Z7525,Z386⟩,⟨Z1379,Z5726,Z1379,Z1379⟩,⟨(R u57 Z2086 57),Z6416,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R (R Z7020 u105 105) u123 123),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z743,Z5184,Z7646,Z743⟩,⟨(R u32 Z1576 32),Z5856,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,Z6599,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7146,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1036,Z5336,(R Z7785 u123 123),Z1036⟩,⟨Z1818,Z6081,Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R Z6746 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3829,(R Z7264 u74 74),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z247,Z4911,(R Z7411 u77 77),Z247⟩,⟨Z1190,Z5557,Z1190,Z1190⟩,⟨Z1991,(R Z6304 u77 77),Z1991,Z1991⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z6915 u74 74) u123 123),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z531,Z5091,(R Z7548 u105 105),Z531⟩,⟨(R u96 Z1440 96),Z5759,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2184 u74 74) u105 105),Z6456,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R u122 Z3092 122),(R (R Z7046 u74 74) u105 105),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z883,Z5223,(R (R Z7671 u105 105) u123 123),Z883⟩,⟨(R u32 Z1628 32),Z5934,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),Z6626,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,(R Z7172 u123 123),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5391,(R Z7810 u123 123),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1847,Z6124,Z1847,Z1847⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6783 u77 77),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3876,(R (R Z7297 u75 75) u77 77),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4947,(R Z7449 u77 77),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1219 32),Z5585,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2017,(R Z6346 u77 77),Z2017,Z2017⟩,⟨(R Z2836 u117 117),(R Z6952 u105 105),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R Z616 u75 75),Z5122,Z7574,(R Z616 u75 75)⟩,⟨(R Z1489 u25 25),Z5798,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R (R Z2240 u75 75) u123 123),(R Z6486 u123 123),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7086,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z969,Z5261,(R Z7741 u105 105),Z969⟩,⟨(R u96 Z1652 96),(R Z6003 u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),(R Z6652 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3566,(R Z7207 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z1119,Z5423,(R Z7842 u123 123),Z1119⟩,⟨Z1873,(R Z6164 u123 123),Z1873,Z1873⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6814,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4752,(R Z7328 u75 75),Z4752,Z4752⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5042,(R (R Z7484 u77 77) u123 123),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5693,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),Z6381,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2890,(R Z6994 u105 105),Z2890,Z2890⟩⟩,⟨⟨Z695,Z5149,(R Z7610 u123 123),Z695⟩,⟨(R u32 Z1532 32),Z5828,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z6566,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3208,Z7112,Z3208,Z3208⟩⟩,⟨⟨Z1002,Z5289,(R Z7761 u123 123),Z1002⟩,⟨(R (R Z1762 u66 66) u97 97),Z6047,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2458 48),Z6698,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3677,(R Z7230 u74 74),Z3677,Z3677⟩⟩,⟨⟨Z1140,Z5473,Z1140,Z1140⟩,⟨Z1932,(R Z6211 u74 74),Z1932,Z1932⟩,⟨Z2678,(R Z6854 u123 123),Z2678,Z2678⟩,⟨Z4797,(R (R Z7360 u75 75) u123 123),Z4797,Z4797⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4876,(R Z7391 u75 75),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1168,Z5529,Z1168,Z1168⟩,⟨Z1971,(R (R Z6268 u75 75) u105 105),Z1971,Z1971⟩,⟨Z2779,Z6889,Z2779,Z2779⟩⟩,⟨⟨Z405,Z5070,Z7530,Z405⟩,⟨(R u89 Z1388 89),Z5733,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2136,(R Z6422 u105 105),Z2136,Z2136⟩,⟨(R u57 Z3002 57),(R Z7025 u123 123),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5191,(R Z7653 u105 105),(R (R Z772 u75 75) u77 77)⟩,⟨(R u32 Z1582 32),Z5861,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2345 u77 77),(R Z6603 u105 105),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3331,(R Z7152 u105 105),Z3331,Z3331⟩⟩,⟨⟨Z1040,Z5358,(R Z7792 u123 123),Z1040⟩,⟨Z1822,Z6088,Z1822,Z1822⟩,⟨(R u112 Z2485 112),(R Z6754 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3833,(R (R Z7270 u74 74) u123 123),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z267,Z4921,(R (R Z7421 u77 77) u123 123),Z267⟩,⟨Z1196,Z5563,Z1196,Z1196⟩,⟨Z1995,(R Z6316 u77 77),Z1995,Z1995⟩,⟨Z2818,(R (R Z6925 u75 75) u105 105),Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5096,(R Z7555 u123 123),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1450 96),Z5767,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2199,Z6464,Z2199,Z2199⟩,⟨Z3105,(R Z7059 u75 75),Z3105,Z3105⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5230,(R Z7676 u123 123),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1636 32),(R Z5962 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),(R Z6631 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3451,(R (R Z7182 u74 74) u75 75),Z3451,Z3451⟩⟩,⟨⟨Z1098,Z5401,(R Z7819 u105 105),Z1098⟩,⟨Z1854,Z6134,Z1854,Z1854⟩,⟨(R u113 Z2605 113),(R (R Z6791 u77 77) u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3880,(R Z7311 u75 75),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z309,Z4973,(R (R Z7459 u77 77) u123 123),Z309⟩,⟨(R u96 Z1235 96),Z5649,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6356,Z2021,Z2021⟩,⟨Z2841,Z6959,Z2841,Z2841⟩⟩,⟨⟨Z628,Z5133,Z7589,Z628⟩,⟨Z1501,Z5809,Z1501,Z1501⟩,⟨(R u48 Z2253 48),Z6538,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7090,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z984 u81 81),Z5265,(R Z7746 u123 123),(R Z984 u81 81)⟩,⟨(R u96 Z1656 96),Z6012,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),(R Z6666 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3591,(R Z7211 u74 74),Z3591,Z3591⟩⟩,⟨⟨Z1125,Z5430,Z1125,Z1125⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6178 u74 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2663,(R Z6822 u105 105),Z2663,Z2663⟩,⟨Z4760,(R Z7334 u75 75),Z4760,Z4760⟩⟩⟩,⟨⟨⟨Z353,Z5050,Z7497,Z353⟩,⟨(R (R Z1330 u25 25) u58 58),Z5697,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u48 Z2050 48),(R Z6393 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7001,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5153,(R Z7614 u105 105),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1546 96),Z5832,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R Z6574 u105 105),Z2295,Z2295⟩,⟨Z3235,Z7128,Z3235,Z3235⟩⟩,⟨⟨Z1015,Z5298,(R Z7768 u123 123),Z1015⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6056,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2467 48),Z6713,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3708,(R Z7234 u74 74),Z3708,Z3708⟩⟩,⟨⟨Z1145,Z5480,Z1145,Z1145⟩,⟨Z1943,(R Z6218 u74 74),Z1943,Z1943⟩,⟨Z2748,Z6859,Z2748,Z2748⟩,⟨Z4808,(R Z7364 u75 75),Z4808,Z4808⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z4887,(R Z7399 u77 77),Z185⟩,⟨Z1178,Z5541,Z1178,Z1178⟩,⟨Z1975,(R Z6280 u75 75),Z1975,Z1975⟩,⟨(R Z2783 u117 117),Z6896,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z478,Z5078,(R Z7537 u123 123),Z478⟩,⟨(R u32 Z1418 32),Z5742,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2143,Z6428,Z2143,Z2143⟩,⟨Z3009,(R Z7032 u123 123),Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5202,Z7659,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),Z5870,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),Z6610,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R Z7157 u105 105),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5374,(R Z7798 u105 105),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1832,(R Z6102 u74 74),Z1832,Z1832⟩,⟨(R u113 Z2549 113),(R Z6758 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3860,(R (R (R Z7276 u74 74) u105 105) u123 123),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4929,(R (R Z7427 u77 77) u105 105),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1200,Z5573,Z1200,Z1200⟩,⟨Z2002,(R (R Z6324 u77 77) u105 105),Z2002,Z2002⟩,⟨Z2822,(R Z6932 u77 77),Z2822,Z2822⟩⟩,⟨⟨Z569,Z5101,(R Z7562 u123 123),Z569⟩,⟨(R u96 Z1457 96),Z5776,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,(R Z6468 u105 105),Z2205,Z2205⟩,⟨(R u57 Z3111 57),(R Z7067 u75 75),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5248,(R Z7687 u123 123),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),Z5982,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),(R Z6638 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3465,(R (R (R Z7195 u74 74) u77 77) u105 105),Z3465,Z3465⟩⟩,⟨⟨Z1102,Z5407,(R (R Z7825 u105 105) u123 123),Z1102⟩,⟨Z1859,(R Z6143 u105 105),Z1859,Z1859⟩,⟨(R Z2626 u123 123),Z6798,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3885,(R Z7316 u75 75),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4999,(R (R Z7468 u77 77) u105 105),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1242 96),Z5661,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2026,Z6368,Z2026,Z2026⟩,⟨Z2865,Z6966,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5140,Z7593,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u89 Z1510 89),Z5814,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2260 48),Z6546,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3181 u58 58),Z7097,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z989,Z5271,(R Z7750 u105 105),Z989⟩,⟨Z1723,Z6030,Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z6674,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3617,(R (R Z7220 u74 74) u105 105),Z3617,Z3617⟩⟩,⟨⟨Z1129,Z5454,Z1129,Z1129⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6194 u74 74),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2670,Z6840,Z2670,Z2670⟩,⟨Z4773,(R Z7339 u75 75),Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z366,Z5058,(R Z7505 u105 105),Z366⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5704,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u112 Z2065 112),Z6398,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2985 122),(R Z7007 u123 123),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z735,Z5160,(R Z7625 u123 123),Z735⟩,⟨(R u96 Z1556 96),Z5839,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2308,Z6582,Z2308,Z2308⟩,⟨(R Z3260 u123 123),Z7133,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z1019,Z5304,(R Z7774 u123 123),Z1019⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6070,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2473 112),Z6727,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3759,(R (R Z7250 u74 74) u105 105),Z3759,Z3759⟩⟩,⟨⟨Z1151,Z5486,Z1151,Z1151⟩,⟨Z1953,(R Z6230 u74 74),Z1953,Z1953⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6864 u105 105),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z4818,(R Z7371 u75 75),Z4818,Z4818⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4903,(R Z7405 u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨Z1186,Z5548,Z1186,Z1186⟩,⟨Z1984,(R Z6292 u75 75),Z1984,Z1984⟩,⟨Z2795,(R (R Z6901 u74 74) u75 75),Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5083,(R Z7544 u123 123),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1426 32),Z5746,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2159 u58 58),(R Z6442 u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3061,(R (R Z7038 u74 74) u77 77),Z3061,Z3061⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5214,(R Z7665 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),Z5883,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R Z6621 u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3397,(R Z7165 u123 123),Z3397,Z3397⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5381,Z7803,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1843,Z6114,Z1843,Z1843⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6771 u75 75),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3864,(R (R Z7285 u74 74) u123 123),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z293,Z4933,(R Z7445 u77 77),Z293⟩,⟨(R u32 Z1209 32),Z5580,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2010,(R Z6332 u77 77),Z2010,Z2010⟩,⟨Z2832,(R (R Z6944 u77 77) u123 123),Z2832,Z2832⟩⟩,⟨⟨Z611,Z5107,Z7569,Z611⟩,⟨Z1480,Z5787,Z1480,Z1480⟩,⟨(R (R Z2236 u105 105) u123 123),Z6476,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3121,(R (R Z7080 u77 77) u123 123),Z3121,Z3121⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5257,Z7736,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1648 96),Z5999,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),(R (R Z6648 u105 105) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3533,(R Z7202 u74 74),Z3533,Z3533⟩⟩,⟨⟨Z1112,Z5415,(R (R Z7832 u105 105) u123 123),Z1112⟩,⟨Z1866,Z6150,Z1866,Z1866⟩,⟨Z2647,Z6802,Z2647,Z2647⟩,⟨Z4741,(R Z7322 u75 75),Z4741,Z4741⟩⟩⟩,⟨⟨⟨Z335,Z5017,(R (R Z7473 u77 77) u105 105),Z335⟩,⟨(R u89 Z1281 89),Z5681,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2035 48),(R Z6375 u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2870,(R Z6975 u105 105),Z2870,Z2870⟩⟩,⟨⟨Z677,Z5145,Z7599,Z677⟩,⟨(R u32 Z1522 32),Z5824,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z6554,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u122 Z3190 122),Z7108,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z993,Z5284,Z7755,Z993⟩,⟨Z1749,(R Z6042 u77 77),Z1749,Z1749⟩,⟨(R u112 Z2435 112),Z6686,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3656,(R (R Z7225 u74 74) u123 123),Z3656,Z3656⟩⟩,⟨⟨Z1134,Z5463,Z1134,Z1134⟩,⟨Z1927,(R (R Z6206 u74 74) u105 105),Z1927,Z1927⟩,⟨Z2674,(R Z6846 u123 123),Z2674,Z2674⟩,⟨Z4779,(R (R Z7355 u75 75) u105 105),Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z379,Z5062,(R Z7510 u123 123),Z379⟩,⟨Z1360,Z5712,Z1360,Z1360⟩,⟨(R u112 Z2073 112),Z6410,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2991 122),Z7015,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z739,Z5174,(R Z7632 u123 123),Z739⟩,⟨(R u96 Z1561 96),Z5852,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2314,(R Z6594 u123 123),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7138 u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1029,Z5323,(R (R Z7780 u105 105) u123 123),Z1029⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6075 u105 105),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2477 112),Z6738,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3763,(R (R Z7258 u74 74) u105 105),Z3763,Z3763⟩⟩,⟨⟨Z1159,Z5499,Z1159,Z1159⟩,⟨Z1957,(R Z6248 u75 75),Z1957,Z1957⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6870,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z4854,(R (R Z7378 u75 75) u105 105),Z4854,Z4854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4868,(R Z7384 u75 75),Z159⟩,⟨Z1165,Z5508,Z1165,Z1165⟩,⟨Z1967,(R (R Z6265 u75 75) u105 105),Z1967,Z1967⟩,⟨Z2776,(R Z6883 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z391,Z5067,Z7526,Z391⟩,⟨Z1380,Z5727,Z1380,Z1380⟩,⟨(R u57 Z2089 57),Z6418,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7021 u105 105),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z749,Z5185,Z7647,Z749⟩,⟨(R u32 Z1577 32),Z5857,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2342 u105 105),Z6600,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7148,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1037,Z5337,Z7786,Z1037⟩,⟨Z1819,Z6082,Z1819,Z1819⟩,⟨(R u112 Z2482 112),(R (R Z6748 u74 74) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3830,(R (R Z7265 u74 74) u105 105),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z261,Z4912,(R Z7413 u77 77),Z261⟩,⟨Z1191,Z5560,Z1191,Z1191⟩,⟨Z1992,(R Z6310 u77 77),Z1992,Z1992⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6918 u75 75),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5092,(R (R Z7550 u105 105) u123 123),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1444 96),Z5760,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6458,Z2189,Z2189⟩,⟨(R u122 Z3093 122),(R Z7049 u74 74),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z894,Z5225,(R Z7672 u105 105),Z894⟩,⟨(R u32 Z1629 32),Z5951,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),Z6628,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3436,(R (R (R Z7173 u74 74) u75 75) u77 77),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5393,(R Z7813 u123 123),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1848,Z6130,Z1848,Z1848⟩,⟨(R u113 Z2558 113),(R (R Z6786 u77 77) u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3877,(R (R (R Z7300 u75 75) u77 77) u105 105),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4953,(R (R Z7451 u77 77) u123 123),(R Z299 u66 66)⟩,⟨(R u32 Z1221 32),Z5592,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,(R Z6348 u77 77),Z2018,Z2018⟩,⟨(R Z2837 u117 117),Z6954,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z617 u74 74),Z5127,(R Z7576 u123 123),(R Z617 u74 74)⟩,⟨(R Z1492 u25 25),Z5805,(R Z1492 u25 25),(R Z1492 u25 25)⟩,⟨(R (R (R Z2241 u75 75) u105 105) u123 123),(R Z6488 u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7087,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z971,Z5262,Z7742,Z971⟩,⟨(R u96 Z1653 96),Z6006,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),Z6656,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3572,(R (R Z7208 u74 74) u105 105),Z3572,Z3572⟩⟩,⟨⟨Z1121,Z5424,(R Z7844 u123 123),Z1121⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6166,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2659,(R Z6816 u123 123),Z2659,Z2659⟩,⟨Z4754,(R (R Z7330 u75 75) u123 123),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5043,(R (R Z7488 u77 77) u123 123),(R (R Z349 u67 67) u69 69)⟩,⟨Z1307,Z5694,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z6384,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2891,Z6995,Z2891,Z2891⟩⟩,⟨⟨Z697,Z5150,Z7611,Z697⟩,⟨(R u32 Z1533 32),Z5829,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z6568,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3222,Z7113,Z3222,Z3222⟩⟩,⟨⟨Z1004,Z5290,Z7762,Z1004⟩,⟨(R (R Z1763 u66 66) u97 97),Z6048,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2461 48),Z6700,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3679,(R (R Z7231 u74 74) u105 105),Z3679,Z3679⟩⟩,⟨⟨Z1142,Z5476,Z1142,Z1142⟩,⟨Z1934,(R Z6212 u74 74),Z1934,Z1934⟩,⟨Z2679,Z6855,Z2679,Z2679⟩,⟨Z4799,(R Z7361 u75 75),Z4799,Z4799⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4880,(R (R Z7393 u75 75) u123 123),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1173,Z5531,Z1173,Z1173⟩,⟨Z1972,(R Z6272 u75 75),Z1972,Z1972⟩,⟨Z2780,Z6891,Z2780,Z2780⟩⟩,⟨⟨Z471,Z5071,(R Z7532 u105 105),Z471⟩,⟨(R u89 Z1397 89),Z5734,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2138,(R Z6423 u105 105),Z2138,Z2138⟩,⟨(R u57 Z3003 57),Z7027,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5192,Z7654,(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1599 96),Z5862,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z6604 u105 105),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3333,(R Z7153 u105 105),Z3333,Z3333⟩⟩,⟨⟨Z1041,Z5362,Z7793,Z1041⟩,⟨Z1824,(R Z6094 u123 123),Z1824,Z1824⟩,⟨(R u112 Z2487 112),(R Z6755 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3835,(R (R Z7272 u74 74) u105 105),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4923,(R Z7422 u77 77),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1197,Z5564,Z1197,Z1197⟩,⟨Z1996,(R Z6318 u77 77),Z1996,Z1996⟩,⟨Z2819,(R Z6926 u75 75),Z2819,Z2819⟩⟩,⟨⟨Z565,Z5097,Z7556,Z565⟩,⟨(R u96 Z1451 96),Z5770,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2202,(R Z6465 u105 105),Z2202,Z2202⟩,⟨(R u57 Z3106 57),(R (R Z7061 u75 75) u105 105),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z920,Z5231,Z7678,Z920⟩,⟨(R u32 Z1638 32),(R Z5970 u77 77),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),(R Z6632 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3452,(R (R Z7183 u74 74) u75 75),Z3452,Z3452⟩⟩,⟨⟨Z1099,Z5404,(R (R Z7821 u105 105) u123 123),Z1099⟩,⟨Z1856,Z6138,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6794,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3881,(R (R Z7313 u75 75) u105 105),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z310,Z4992,(R (R Z7461 u77 77) u105 105),Z310⟩,⟨(R u96 Z1236 96),Z5652,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2022,Z6362,Z2022,Z2022⟩,⟨Z2843,Z6961,Z2843,Z2843⟩⟩,⟨⟨Z634,Z5137,(R Z7590 u105 105),Z634⟩,⟨(R u89 Z1503 89),Z5811,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2254 48),Z6540,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,Z7091,Z3158,Z3158⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5266,Z7747,(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1657 96),Z6014,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),(R Z6668 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3614,(R (R Z7213 u74 74) u123 123),Z3614,Z3614⟩⟩,⟨⟨Z1126,Z5436,Z1126,Z1126⟩,⟨Z1899,(R Z6182 u74 74),Z1899,Z1899⟩,⟨Z2664,Z6823,Z2664,Z2664⟩,⟨Z4763,(R Z7335 u75 75),Z4763,Z4763⟩⟩⟩,⟨⟨⟨Z354,Z5053,(R Z7499 u123 123),Z354⟩,⟨(R Z1333 u58 58),Z5698,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2058 112),(R Z6394 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7002 u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R Z721 u77 77),Z5155,(R (R Z7616 u105 105) u123 123),(R Z721 u77 77)⟩,⟨(R u96 Z1547 96),Z5833,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,(R Z6576 u105 105),Z2302,Z2302⟩,⟨Z3251,Z7129,Z3251,Z3251⟩⟩,⟨⟨Z1016,Z5299,(R Z7769 u105 105),Z1016⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6062,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2468 48),(R Z6715 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3715,(R (R Z7236 u74 74) u123 123),Z3715,Z3715⟩⟩,⟨⟨Z1146,Z5482,Z1146,Z1146⟩,⟨Z1948,(R (R Z6225 u74 74) u123 123),Z1948,Z1948⟩,⟨Z2749,(R Z6861 u123 123),Z2749,Z2749⟩,⟨Z4812,(R (R Z7368 u75 75) u123 123),Z4812,Z4812⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z4900,(R Z7401 u77 77),Z186⟩,⟨Z1180,Z5543,Z1180,Z1180⟩,⟨Z1976,(R (R Z6286 u75 75) u123 123),Z1976,Z1976⟩,⟨(R Z2784 u117 117),Z6897,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5080,Z7538,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1419 32),Z5743,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2145,Z6432,Z2145,Z2145⟩,⟨(R u57 Z3015 57),Z7033,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5203,(R Z7660 u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),Z5871,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),Z6612,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3393,Z7159,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5376,(R Z7799 u105 105),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1833,(R Z6106 u75 75),Z1833,Z1833⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R Z6762 u74 74) u123 123),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3861,(R (R Z7277 u74 74) u105 105),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z287,Z4930,(R Z7429 u77 77),Z287⟩,⟨Z1201,Z5574,Z1201,Z1201⟩,⟨Z2004,(R Z6326 u77 77),Z2004,Z2004⟩,⟨Z2823,(R Z6934 u77 77),Z2823,Z2823⟩⟩,⟨⟨Z588,Z5104,Z7563,Z588⟩,⟨(R u96 Z1458 96),Z5784,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2207,Z6470,Z2207,Z2207⟩,⟨Z3115,(R (R Z7075 u77 77) u105 105),Z3115,Z3115⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5253,Z7733,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5990,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),(R Z6639 u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3510,(R (R Z7196 u74 74) u77 77),Z3510,Z3510⟩⟩,⟨⟨Z1104,Z5411,(R Z7826 u105 105),Z1104⟩,⟨Z1860,(R Z6144 u105 105),Z1860,Z1860⟩,⟨Z2628,(R Z6799 u105 105),Z2628,Z2628⟩,⟨Z3886,(R (R Z7318 u75 75) u123 123),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5001,(R (R Z7469 u77 77) u105 105),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1244 96),Z5666,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2027,Z6372,Z2027,Z2027⟩,⟨Z2866,(R Z6969 u123 123),Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5141,(R Z7595 u123 123),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R Z1516 u77 77),Z5815,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2261 48),Z6548,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,(R Z7100 u105 105),Z3182,Z3182⟩⟩,⟨⟨Z990,Z5272,(R (R Z7752 u105 105) u123 123),Z990⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6034 u74 74),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),Z6676,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3618,(R Z7221 u74 74),Z3618,Z3618⟩⟩,⟨⟨Z1130,Z5455,Z1130,Z1130⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6198 u74 74),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2671,(R Z6841 u105 105),Z2671,Z2671⟩,⟨Z4774,(R (R Z7341 u75 75) u123 123),Z4774,Z4774⟩⟩⟩,⟨⟨⟨Z374,Z5059,Z7506,Z374⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5706,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u112 Z2067 112),Z6400,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2988 122),(R Z7009 u105 105),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z736,Z5164,Z7626,Z736⟩,⟨(R u96 Z1558 96),Z5843,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,Z6584,Z2310,Z2310⟩,⟨Z3261,(R Z7135 u123 123),Z3261,Z3261⟩⟩,⟨⟨Z1021,Z5305,(R Z7776 u105 105),Z1021⟩,⟨Z1796,Z6072,Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R Z6729 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3760,(R Z7251 u74 74),Z3760,Z3760⟩⟩,⟨⟨Z1154,Z5487,Z1154,Z1154⟩,⟨Z1954,(R (R Z6234 u75 75) u77 77),Z1954,Z1954⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6865 u105 105),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z4820,(R Z7373 u75 75),Z4820,Z4820⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4904,(R Z7406 u77 77),(R (R Z190 u66 66) u67 67)⟩,⟨Z1187,Z5550,Z1187,Z1187⟩,⟨Z1988,(R Z6296 u77 77),Z1988,Z1988⟩,⟨Z2796,(R Z6903 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z518,Z5086,Z7545,Z518⟩,⟨(R u32 Z1430 32),Z5748,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2162 u58 58),(R Z6444 u123 123),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3074 u58 58),(R Z7039 u74 74),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5216,(R Z7667 u105 105),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),(R Z5887 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R Z6622 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3399,Z7166,Z3399,Z3399⟩⟩,⟨⟨Z1070,Z5386,Z7804,Z1070⟩,⟨Z1844,Z6118,Z1844,Z1844⟩,⟨(R u113 Z2554 113),(R (R Z6772 u75 75) u105 105),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3873,(R (R Z7288 u74 74) u123 123),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4936,(R (R Z7446 u77 77) u105 105),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1215 32),Z5581,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,(R Z6336 u77 77),Z2014,Z2014⟩,⟨Z2833,Z6947,Z2833,Z2833⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5110,(R Z7571 u105 105),(R (R Z612 u74 74) u75 75)⟩,⟨Z1482,Z5788,Z1482,Z1482⟩,⟨(R (R Z2237 u75 75) u105 105),Z6478,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u57 Z3124 57),(R Z7081 u77 77),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5258,Z7737,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1649 96),Z6000,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),(R Z6649 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3534,(R Z7203 u74 74),Z3534,Z3534⟩⟩,⟨⟨Z1113,Z5416,(R Z7835 u123 123),Z1113⟩,⟨Z1869,Z6154,Z1869,Z1869⟩,⟨Z2648,(R Z6804 u123 123),Z2648,Z2648⟩,⟨Z4743,(R Z7323 u75 75),Z4743,Z4743⟩⟩⟩,⟨⟨⟨Z336,Z5019,(R Z7474 u77 77),Z336⟩,⟨(R u89 (R u73 Z1283 73) 89),Z5684,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u48 Z2038 48),(R Z6376 u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2879,Z6978,Z2879,Z2879⟩⟩,⟨⟨Z678,Z5146,(R Z7603 u123 123),Z678⟩,⟨(R u32 Z1523 32),Z5825,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),Z6556,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u122 Z3191 122),Z7109,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z996,Z5286,(R Z7757 u123 123),Z996⟩,⟨Z1750,(R Z6044 u77 77),Z1750,Z1750⟩,⟨(R u112 Z2436 112),Z6688,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3658,(R Z7226 u74 74),Z3658,Z3658⟩⟩,⟨⟨Z1137,Z5464,Z1137,Z1137⟩,⟨Z1929,(R (R Z6208 u74 74) u105 105),Z1929,Z1929⟩,⟨Z2675,Z6848,Z2675,Z2675⟩,⟨Z4789,(R Z7356 u75 75),Z4789,Z4789⟩⟩⟩,⟨⟨⟨Z380,Z5063,Z7522,Z380⟩,⟨Z1368,Z5715,Z1368,Z1368⟩,⟨(R u112 Z2074 112),Z6412,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z7016 u105 105),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z740,Z5178,Z7643,Z740⟩,⟨(R u32 Z1573 32),Z5853,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,(R Z6596 u123 123),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7139,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1030,Z5330,(R Z7781 u105 105),Z1030⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6076 u105 105),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2478 112),Z6739,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3764,(R Z7259 u74 74),Z3764,Z3764⟩⟩,⟨⟨Z1160,Z5502,Z1160,Z1160⟩,⟨Z1959,(R Z6254 u75 75),Z1959,Z1959⟩,⟨Z2771,(R Z6872 u123 123),Z2771,Z2771⟩,⟨Z4859,(R (R Z7379 u75 75) u105 105),Z4859,Z4859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4874,(R (R Z7386 u75 75) u123 123),Z160⟩,⟨Z1166,Z5524,Z1166,Z1166⟩,⟨Z1969,(R (R Z6266 u75 75) u105 105),Z1969,Z1969⟩,⟨Z2777,(R Z6884 u74 74),Z2777,Z2777⟩⟩,⟨⟨Z403,Z5068,Z7527,Z403⟩,⟨(R Z1382 u25 25),Z5730,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u57 Z2095 57),Z6420,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 Z2998 122),Z7022,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z770,Z5186,Z7648,Z770⟩,⟨(R u32 Z1578 32),Z5858,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6601 u105 105),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7150 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1038,Z5339,(R Z7789 u123 123),Z1038⟩,⟨Z1820,Z6084,Z1820,Z1820⟩,⟨(R u112 Z2483 112),(R Z6750 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3831,(R Z7266 u74 74),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z262,Z4916,(R Z7415 u77 77),Z262⟩,⟨Z1193,Z5561,Z1193,Z1193⟩,⟨Z1993,(R Z6312 u77 77),Z1993,Z1993⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6920 u75 75),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5093,(R Z7551 u105 105),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1445 96),Z5764,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,Z6460,Z2193,Z2193⟩,⟨(R u122 Z3094 122),(R (R Z7051 u74 74) u123 123),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5227,Z7673,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1632 32),Z5954,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),(R Z6629 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3437,(R (R Z7180 u74 74) u75 75),Z3437,Z3437⟩⟩,⟨⟨Z1095,Z5394,(R Z7817 u123 123),Z1095⟩,⟨Z1851,Z6131,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R Z6787 u77 77),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3878,(R (R (R Z7305 u75 75) u77 77) u123 123),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z300,Z4959,(R Z7452 u77 77),Z300⟩,⟨(R u96 Z1229 96),Z5603,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2019,Z6350,Z2019,Z2019⟩,⟨(R Z2839 u117 117),Z6955,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z621,Z5129,Z7577,Z621⟩,⟨(R u89 Z1497 89),Z5806,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2242,Z6492,Z2242,Z2242⟩,⟨(R Z3154 u121 121),(R Z7088 u105 105),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z980,Z5263,Z7743,Z980⟩,⟨(R u96 Z1654 96),Z6008,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z6658,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3578,(R Z7209 u74 74),Z3578,Z3578⟩⟩,⟨⟨Z1122,Z5427,(R Z7848 u123 123),Z1122⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6168,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2660,Z6819,Z2660,Z2660⟩,⟨Z4757,(R Z7331 u75 75),Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5046,Z7491,(R Z350 u69 69)⟩,⟨Z1321,Z5695,Z1321,Z1321⟩,⟨(R u48 Z2047 48),Z6386,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2892,Z6997,Z2892,Z2892⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5151,(R Z7612 u105 105),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1534 32),Z5830,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z6570,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3228,Z7114,Z3228,Z3228⟩⟩,⟨⟨Z1005,Z5293,(R Z7764 u123 123),Z1005⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,⟨(R u48 Z2462 48),(R Z6710 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3680,(R Z7232 u74 74),Z3680,Z3680⟩⟩,⟨⟨Z1143,Z5477,Z1143,Z1143⟩,⟨Z1936,(R Z6214 u74 74),Z1936,Z1936⟩,⟨Z2680,(R Z6856 u105 105),Z2680,Z2680⟩,⟨Z4803,(R Z7362 u75 75),Z4803,Z4803⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4881,(R Z7394 u75 75),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1175,Z5537,Z1175,Z1175⟩,⟨Z1973,(R Z6276 u75 75),Z1973,Z1973⟩,⟨(R Z2781 u117 117),(R Z6894 u105 105),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z472,Z5072,Z7533,Z472⟩,⟨(R (R Z1411 u75 75) u123 123),Z5738,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨Z2140,(R Z6424 u105 105),Z2140,Z2140⟩,⟨Z3005,(R Z7029 u123 123),Z3005,Z3005⟩⟩,⟨⟨(R Z774 u77 77),Z5196,Z7655,(R Z774 u77 77)⟩,⟨(R u96 Z1600 96),Z5867,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6606,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3335,(R Z7154 u105 105),Z3335,Z3335⟩⟩,⟨⟨Z1042,Z5368,(R Z7796 u123 123),Z1042⟩,⟨Z1826,Z6098,Z1826,Z1826⟩,⟨(R u113 Z2506 113),(R Z6756 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3841,(R (R Z7273 u74 74) u105 105),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4926,(R Z7424 u77 77),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1198,Z5565,Z1198,Z1198⟩,⟨Z1997,(R Z6320 u77 77),Z1997,Z1997⟩,⟨Z2820,(R Z6927 u75 75),Z2820,Z2820⟩⟩,⟨⟨Z567,Z5098,Z7557,Z567⟩,⟨(R u96 Z1452 96),Z5772,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,(R Z6466 u105 105),Z2203,Z2203⟩,⟨Z3108,(R Z7064 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z922,Z5236,(R Z7680 u123 123),Z922⟩,⟨(R u32 Z1642 32),Z5974,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),(R Z6634 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3456,(R (R (R Z7186 u74 74) u75 75) u123 123),Z3456,Z3456⟩⟩,⟨⟨Z1100,Z5405,(R Z7822 u105 105),Z1100⟩,⟨Z1857,(R Z6141 u105 105),Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z6796,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3882,(R Z7314 u75 75),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z320,Z4996,(R Z7463 u77 77),Z320⟩,⟨(R u96 Z1238 96),Z5657,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2024,Z6364,Z2024,Z2024⟩,⟨Z2862,Z6962,Z2862,Z2862⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5138,Z7591,(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u89 Z1505 89),Z5812,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2255 48),(R Z6542 u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3179 u58 58),(R Z7093 u123 123),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5267,(R Z7748 u105 105),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1658 96),(R Z6022 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),Z6670,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3615,(R Z7214 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z1127,Z5448,Z1127,Z1127⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6185 u74 74),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2666,(R Z6827 u123 123),Z2666,Z2666⟩,⟨Z4767,(R (R Z7336 u75 75) u105 105),Z4767,Z4767⟩⟩⟩,⟨⟨⟨Z359,Z5056,Z7502,Z359⟩,⟨(R u89 Z1335 89),Z5699,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2061 112),(R Z6395 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R u57 (R Z2916 u25 25) 57) u58 58),Z7003,(R (R u57 (R Z2916 u25 25) 57) u58 58),(R (R u57 (R Z2916 u25 25) 57) u58 58)⟩⟩,⟨⟨(R Z723 u74 74),Z5156,(R Z7617 u105 105),(R Z723 u74 74)⟩,⟨(R u96 Z1548 96),Z5835,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2304,Z6578,Z2304,Z2304⟩,⟨Z3252,(R Z7130 u105 105),Z3252,Z3252⟩⟩,⟨⟨Z1017,Z5302,Z7770,Z1017⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6064,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2471 48),(R Z6724 u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3733,(R Z7248 u74 74),Z3733,Z3733⟩⟩,⟨⟨Z1147,Z5483,Z1147,Z1147⟩,⟨Z1950,(R (R Z6226 u74 74) u123 123),Z1950,Z1950⟩,⟨Z2750,Z6862,Z2750,Z2750⟩,⟨Z4816,(R Z7369 u75 75),Z4816,Z4816⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z4901,(R Z7403 u77 77),Z187⟩,⟨Z1184,Z5545,Z1184,Z1184⟩,⟨Z1977,(R (R Z6288 u75 75) u123 123),Z1977,Z1977⟩,⟨(R Z2785 u117 117),(R Z6899 u123 123),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5081,(R Z7539 u105 105),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1424 32),Z5744,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2151,Z6434,Z2151,Z2151⟩,⟨Z3018,(R Z7036 u123 123),Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5211,Z7662,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),Z5872,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),Z6614,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,(R Z7161 u123 123),Z3394,Z3394⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5378,(R (R Z7801 u105 105) u123 123),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1834,(R Z6110 u77 77),Z1834,Z1834⟩,⟨(R u113 Z2551 113),(R Z6765 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3862,(R Z7278 u74 74),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z288,Z4931,(R (R Z7432 u77 77) u123 123),Z288⟩,⟨(R u32 Z1203 32),Z5576,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2006,(R Z6328 u77 77),Z2006,Z2006⟩,⟨Z2830,(R (R Z6939 u77 77) u105 105),Z2830,Z2830⟩⟩,⟨⟨Z590,Z5105,(R Z7566 u123 123),Z590⟩,⟨Z1466,Z5785,Z1466,Z1466⟩,⟨Z2208,Z6472,Z2208,Z2208⟩,⟨(R u57 Z3117 57),(R Z7076 u77 77),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z936,Z5254,(R Z7734 u105 105),Z936⟩,⟨(R u96 Z1646 96),Z5994,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),(R Z6640 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3512,(R (R Z7197 u74 74) u77 77),Z3512,Z3512⟩⟩,⟨⟨Z1105,Z5413,(R (R Z7828 u105 105) u123 123),Z1105⟩,⟨Z1864,Z6146,Z1864,Z1864⟩,⟨Z2645,Z6800,Z2645,Z2645⟩,⟨Z4734,(R Z7319 u75 75),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5007,(R (R Z7470 u77 77) u105 105),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1245 96),Z5671,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2028,(R Z6373 u105 105),Z2028,Z2028⟩,⟨Z2867,Z6970,Z2867,Z2867⟩⟩,⟨⟨Z671,Z5143,Z7596,Z671⟩,⟨(R u32 Z1520 32),Z5816,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),Z6550,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3184 u58 58),(R Z7105 u123 123),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z991,Z5277,(R Z7753 u105 105),Z991⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6038 u75 75),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2433 112),(R Z6682 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3619,(R Z7222 u74 74),Z3619,Z3619⟩⟩,⟨⟨Z1131,Z5459,Z1131,Z1131⟩,⟨Z1924,(R Z6200 u74 74),Z1924,Z1924⟩,⟨Z2672,Z6842,Z2672,Z2672⟩,⟨Z4775,(R Z7353 u75 75),Z4775,Z4775⟩⟩⟩,⟨⟨⟨Z377,Z5060,Z7507,Z377⟩,⟨(R u122 Z1348 122),Z5707,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2070 112),Z6402,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z2989 122),Z7012,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z737,Z5167,(R Z7628 u123 123),Z737⟩,⟨(R u96 Z1559 96),Z5848,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2312,Z6586,Z2312,Z2312⟩,⟨(R Z3262 u123 123),Z7136,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z1023,Z5306,(R Z7777 u105 105),Z1023⟩,⟨Z1797,(R Z6073 u105 105),Z1797,Z1797⟩,⟨(R u112 Z2475 112),Z6734,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3761,(R (R Z7255 u74 74) u123 123),Z3761,Z3761⟩⟩,⟨⟨Z1155,Z5490,Z1155,Z1155⟩,⟨Z1955,(R Z6240 u75 75),Z1955,Z1955⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z6867 u105 105) u123 123),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z4822,(R (R Z7375 u75 75) u123 123),Z4822,Z4822⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4906,(R (R Z7409 u77 77) u123 123),(R (R Z191 u66 66) u67 67)⟩,⟨Z1188,Z5551,Z1188,Z1188⟩,⟨Z1989,(R Z6300 u77 77),Z1989,Z1989⟩,⟨Z2797,(R Z6911 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z519,Z5087,(R Z7546 u105 105),Z519⟩,⟨(R u32 Z1431 32),Z5751,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2176 122),Z6448,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3075 u58 58),(R Z7040 u74 74),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5217,(R Z7668 u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),Z5907,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R Z6623 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3432,(R Z7168 u123 123),Z3432,Z3432⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5388,(R Z7806 u123 123),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1845,Z6120,Z1845,Z1845⟩,⟨(R u113 Z2555 113),(R Z6774 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3874,(R Z7289 u74 74),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4940,(R Z7447 u77 77),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1216 32),Z5582,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2015,(R (R Z6342 u77 77) u123 123),Z2015,Z2015⟩,⟨(R Z2834 u117 117),Z6949,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5111,Z7572,(R (R Z613 u74 74) u75 75)⟩,⟨Z1486,Z5792,Z1486,Z1486⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),Z6480,(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,⟨Z3141,Z7083,Z3141,Z3141⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5259,(R Z7739 u123 123),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1650 96),(R Z6001 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),(R Z6650 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3536,(R Z7205 u74 74),Z3536,Z3536⟩⟩,⟨⟨Z1114,Z5417,Z7836,Z1114⟩,⟨Z1870,Z6156,Z1870,Z1870⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6808,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4745,(R (R Z7325 u75 75) u105 105),Z4745,Z4745⟩⟩⟩,⟨⟨⟨Z346,Z5028,(R (R Z7477 u77 77) u123 123),Z346⟩,⟨(R u89 (R u73 Z1286 73) 89),Z5686,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u48 Z2039 48),Z6378,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2887,(R Z6980 u123 123),Z2887,Z2887⟩⟩,⟨⟨Z679,Z5147,(R Z7605 u105 105),Z679⟩,⟨(R u32 Z1530 32),Z5826,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),(R Z6562 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3192,Z7110,Z3192,Z3192⟩⟩,⟨⟨Z998,Z5287,Z7758,Z998⟩,⟨(R (R Z1760 u66 66) u97 97),Z6045,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2437 112),(R Z6694 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3672,(R Z7228 u74 74),Z3672,Z3672⟩⟩,⟨⟨Z1138,Z5469,Z1138,Z1138⟩,⟨Z1930,(R Z6209 u74 74),Z1930,Z1930⟩,⟨Z2676,(R Z6849 u105 105),Z2676,Z2676⟩,⟨Z4791,(R Z7357 u75 75),Z4791,Z4791⟩⟩⟩,⟨⟨⟨Z382,Z5064,Z7523,Z382⟩,⟨Z1370,Z5720,Z1370,Z1370⟩,⟨(R u112 Z2076 112),Z6413,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7017 u105 105),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z741,Z5182,Z7644,Z741⟩,⟨(R u32 Z1574 32),Z5854,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2316,Z6597,Z2316,Z2316⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7143 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1031,Z5332,Z7782,Z1031⟩,⟨(R (R Z1815 u67 67) u97 97),Z6078,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2479 112),(R Z6741 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3827,(R Z7260 u74 74),Z3827,Z3827⟩⟩,⟨⟨Z1161,Z5503,Z1161,Z1161⟩,⟨Z1960,(R Z6258 u75 75),Z1960,Z1960⟩,⟨Z2773,(R Z6876 u123 123),Z2773,Z2773⟩,⟨Z4860,(R (R (R Z7381 u75 75) u105 105) u123 123),Z4860,Z4860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34429 ok34429)
