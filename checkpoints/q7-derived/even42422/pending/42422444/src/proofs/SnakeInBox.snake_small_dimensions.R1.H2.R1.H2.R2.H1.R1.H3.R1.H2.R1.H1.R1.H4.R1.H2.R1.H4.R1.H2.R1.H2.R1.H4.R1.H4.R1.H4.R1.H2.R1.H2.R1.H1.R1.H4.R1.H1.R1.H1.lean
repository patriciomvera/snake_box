import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s26914 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9002902895471056437256) (lf 1106053) (lf 1106053)) (node (lf 105015105872015) (lf 11408850966) (lf 105015105872015) (lf 105015105872015)) (node (lf 134705007206611) (lf 9224416987425234813010) (lf 134705007206611) (lf 134705007206611)) (lf 1153060609606779068)) (node (node (lf 112709673787531) (lf 9224254819355742208012) (lf 112709673787531) (lf 112709673787531)) (node (lf 67623924883483) (lf 891820483057057818) (lf 67623924883483) (lf 67623924883483)) (lf 6241820701) (lf 3293511)) (node (node (lf 1253401) (lf 9002902898769591320590) (lf 1253401) (lf 1253401)) (node (lf 118211393167559) (lf 127554355527716) (lf 118211393167559) (lf 118211393167559)) (lf 2023655) (lf 7379481334988652527632)) (node (node (lf 57727112224777) (lf 9224137730163476873236) (lf 57727112224777) (lf 57727112224777)) (node (lf 990906280989769924) (lf 135251339690026) (lf 990906280989769924) (lf 990906280989769924)) (lf 64329148440629) (lf 6124985639985762959368))) (node (node (node (lf 13221798021) (lf 9224479997138087886856) (lf 13221798021) (lf 13221798021)) (node (lf 16174686377) (lf 1098987168514752534) (lf 16174686377) (lf 16174686377)) (lf 47834326425623) (lf 3219847)) (node (node (lf 43432789811215) (lf 9224470992137856385036) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058205) (lf 1098989367538040858) (lf 12685058205) (lf 12685058205)) (lf 14967070879) (lf 3490145)) (node (node (lf 85837127663781805736280084) (lf 137448483930126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912455614661) (lf 9224137740059081523238) (lf 114912455614661) (lf 114912455614661)) (lf 136905372803241) (lf 7600896314765679738910)) (node (node (lf 128105521160329) (lf 9224281845351552991252) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197967) (lf 9076707919149887209540) (lf 13893197967) (lf 13893197967)) (lf 2023543) (lf 945830694041600008))) (node (node (node (lf 92918464454791) (lf 891789696731103244) (lf 92918464454791) (lf 92918464454791)) (node (lf 16443220149) (lf 1108013059601661974) (lf 16443220149) (lf 16443220149)) (lf 8120901657) (lf 3457297)) (node (node (lf 79724190736521) (lf 1107963581577740302) (lf 79724190736521) (lf 79724190736521)) (node (lf 96718788214909369626001440) (lf 1126035154961088538) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1777873) (lf 3277173)) (node (node (lf 1319057) (lf 765693303332225044) (lf 1319057) (lf 1319057)) (node (lf 8560262138234951729288) (lf 137450094542886) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846250155) (lf 1318934)) (node (node (lf 129205167022219) (lf 93461307146262) (lf 129205167022219) (lf 129205167022219)) (node (lf 14027432081) (lf 8560199086184591867974) (lf 14027432081) (lf 14027432081)) (lf 140204310323415) (lf 1125974681820807176))) (node (node (node (lf 11476770955) (lf 6125057699778824273932) (lf 11476770955) (lf 11476770955)) (node (lf 12819292327) (lf 765703198936973338) (lf 12819292327) (lf 12819292327)) (lf 121510733439179) (lf 3195179)) (node (node (lf 679963) (lf 7231889366900686536718) (lf 679963) (lf 679963)) (node (lf 178126521466949) (lf 8560172045895129923620) (lf 178126521466949) (lf 178126521466949)) (lf 15638241445) (lf 963877534184423468)) (node (node (lf 30239724216359) (lf 9076536755975767752724) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 7748542331546732412970) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1974385) (lf 1108000965712068690)) (node (node (lf 846771849111306380) (lf 11006148630) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119860996235458) (lf 115462277578826) (lf 119860996235458) (lf 119860996235458)) (lf 9445854497302812229816) (lf 7453250292487068925960)))) (node (node (node (node (lf 1597575) (lf 9076707886164538376200) (lf 1597575) (lf 1597575)) (node (lf 7010555477762724118670) (lf 891820483057057814) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470319253) (lf 9076897078030818508882) (lf 134704470319253) (lf 134704470319253)) (lf 17114816759)) (node (node (lf 95118293082253) (lf 9224263826554996965388) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325099) (lf 13153894426) (lf 12819325099) (lf 12819325099)) (lf 14832853149) (lf 3244363)) (node (node (lf 828750302635262088) (lf 9076707889463073259534) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 7896134315035445444742) (lf 134151425392676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16577781927) (lf 7600770210677578252312)) (node (node (lf 128104447402149) (lf 9002893894868871446548) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523139655) (lf 9224480015829785559082) (lf 44535523139655) (lf 44535523139655)) (lf 13724918087124272185396) (lf 8559955857719852957704))) (node (node (node (lf 13355786375) (lf 666609712409772044) (lf 13355786375) (lf 13355786375)) (node (lf 12483739828) (lf 1044946171204288534) (lf 12483739828) (lf 12483739828)) (lf 119311441748167) (lf 3482023)) (node (node (lf 96216999387275) (lf 7748299121773691174926) (lf 96216999387275) (lf 96216999387275)) (node (lf 16980091037) (lf 1098993765584617498) (lf 16980091037) (lf 16980091037)) (lf 17114587343) (lf 3228003)) (node (node (lf 990879889489035404) (lf 765693303332192276) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 128107132035271) (lf 9224254833649393369126) (lf 128107132035271) (lf 128107132035271)) (lf 8855486620552901755048) (lf 9298059825442386935848)) (node (node (lf 8560118005452542083208) (lf 127553281785876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14966972559) (lf 9002956971651933814852) (lf 14966972559) (lf 14966972559)) (lf 66528440148023) (lf 1107960283042856968))) (node (node (node (lf 92918464454789) (lf 9395421196) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716973625493) (lf 16778215446) (lf 101716973625493) (lf 101716973625493)) (lf 14564384921) (lf 3195173)) (node (node (lf 114908697059465) (lf 882783596853805070) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548473) (lf 8560036937906308562980) (lf 1548473) (lf 1548473)) (lf 942183) (lf 3252619)) (node (node (lf 160532187643941) (lf 1044916484389945364) (lf 160532187643941) (lf 160532187643941)) (node (lf 58829174317131) (lf 8560172049193664806954) (lf 58829174317131) (lf 58829174317131)) (lf 16175161519) (lf 93467145748506)) (node (node (lf 1053944579064422538) (lf 127550328356886) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1728595) (lf 8560235114981610897478) (lf 1728595) (lf 1728595)) (lf 1117028512710705334) (lf 7305649318299359805448))) (node (node (node (lf 13624500363) (lf 7231871351402665394188) (lf 13624500363) (lf 13624500363)) (node (lf 8120639543) (lf 1044926379994693658) (lf 8120639543) (lf 8120639543)) (lf 138003676356819) (lf 3473717)) (node (node (lf 5704687637) (lf 93468018163726) (lf 5704687637) (lf 5704687637)) (node (lf 117111747289221) (lf 7453376408669798318116) (lf 117111747289221) (lf 117111747289221)) (lf 1099005867796758692) (lf 963877535123947578)) (node (node (lf 1324114369164197927) (lf 7305658332095684329492) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 44535388921925) (lf 9076707904856236048426) (lf 44535388921925) (lf 44535388921925)) (lf 16174948529) (lf 7231754255613330292744)) (node (node (lf 97318524510375) (lf 891803990382395414) (lf 97318524510375) (lf 97318524510375)) (node (lf 64327135158341) (lf 127556905664586) (lf 64327135158341) (lf 64327135158341)) (lf 69827377979499) (lf 9002776794681489833992)))) (node (node (node (node (lf 10000343173) (lf 9002956938666584981512) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 13153894422) (lf 11879702701) (lf 11879702701)) (node (lf 134704470204565) (lf 135255500439656) (lf 134704470204565) (lf 134704470204565)) (lf 9445881521099733975230)) (node (node (lf 6346382602072256233604) (lf 115458116829196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1126004373065261226) (lf 909835981346619418) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 16980353229) (lf 3293523)) (node (node (lf 2080612379) (lf 9002956941965119864846) (lf 2080612379) (lf 2080612379)) (node (lf 1646665) (lf 9224480012531250675748) (lf 1646665) (lf 1646665)) (lf 13282196226605860044840) (lf 7600842268271616311320)) (node (node (lf 128105521160359) (lf 7748524305053594992660) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027448523) (lf 108864805060676) (lf 14027448523) (lf 14027448523)) (lf 136905641074869) (lf 9224038644374604775432))) (node (node (node (lf 891803995215036551) (lf 8559955859918876213260) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1482805) (lf 1126010965704917014) (lf 1482805) (lf 1482805)) (lf 135804116164807) (lf 3293449)) (node (node (lf 7600770206283894702214) (lf 78067070582798) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819325087) (lf 1099005860212703258) (lf 12819325087) (lf 12819325087)) (lf 1827037) (lf 3178857)) (node (node (lf 104464343359630) (lf 945837291111366676) (lf 104464343359630) (lf 104464343359630)) (node (lf 128107132035269) (lf 9224281855247157641254) (lf 128107132035269) (lf 128107132035269)) (lf 1925227) (lf 7600959373956556062766)) (node (node (lf 32438747504683) (lf 134150351650836) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965257) (lf 9076843027138708570180) (lf 7583965257) (lf 7583965257)) (lf 113039213253971786519593046) (lf 765686706262458376))) (node (node (node (lf 110512261177481) (lf 747674506507796492) (lf 110512261177481) (lf 110512261177481)) (node (lf 9002857885867424645268) (lf 747687700647411738) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16711885001) (lf 3326245)) (node (node (lf 7674638256168252850316) (lf 9529671694) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1614019) (lf 7231889378995314442276) (lf 1614019) (lf 1614019)) (lf 1925349) (lf 3187075)) (node (node (lf 125906229469349) (lf 1125981278890573844) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486246157188972619) (lf 9224254835848416624682) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 15503843503) (lf 134149076582426)) (node (node (lf 97318390292621) (lf 137447140966422) (lf 97318390292621) (lf 97318390292621)) (node (lf 7718215763) (lf 9224317901636362715206) (lf 7718215763) (lf 7718215763)) (lf 136905775554793) (lf 9076536749378697986056))) (node (node (node (lf 42333143965709) (lf 7748398199865981878284) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 882798990016725018) (lf 16711622839) (lf 16711622839)) (lf 1126021967399051474) (lf 3195205)) (node (node (lf 117110136348821) (lf 8560172033800502018062) (lf 117110136348821) (lf 117110136348821)) (node (lf 8412670170696942895236) (lf 9224263839749136498724) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274535) (lf 7600743184681767469072)) (node (node (lf 1035923583082487942) (lf 9076545763175022510100) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132458639373) (lf 9002956957358282653738) (lf 51132458639373) (lf 51132458639373)) (lf 8255348851) (lf 639585915622244360)) (node (node (lf 11879702695) (lf 1098969576328445974) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 134153975529546) (lf 48933972254741) (lf 48933972254741)) (lf 140204578791611) (lf 7748515291257270468616)))) (node (node (node (node (lf 11074117765) (lf 134149546344456) (lf 11074117765) (lf 11074117765)) (node (lf 11879686313) (lf 909835981346619414) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834291348) (lf 135256305746036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105597)) (node (node (lf 7527046286980775231620) (lf 9224416948942327840780) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685107373) (lf 1098987168514752538) (lf 12685107373) (lf 12685107373)) (lf 8523604047) (lf 3318163)) (node (node (lf 6107160603) (lf 9003056021156922195982) (lf 6107160603) (lf 6107160603)) (node (lf 40136939708425) (lf 7748398214159633039398) (lf 40136939708425) (lf 40136939708425)) (lf 132506789388457) (lf 7600896313666168111132)) (node (node (lf 101716168319113) (lf 9224263830953043476500) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439695047) (lf 7748542345840383574084) (lf 122609439695047) (lf 122609439695047)) (lf 1135043461982748852) (lf 765686706262425608))) (node (node (node (lf 40134926016521) (lf 76967558955020) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622741) (lf 1108000964973576214) (lf 12416622741) (lf 12416622741)) (lf 1108004270019068102) (lf 3293453)) (node (node (lf 7600842271574514024582) (lf 945833992576483342) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 17114325175) (lf 16509747226) (lf 17114325175) (lf 17114325175)) (lf 1826977) (lf 3285391)) (node (node (lf 270353) (lf 1107966880112623636) (lf 270353) (lf 270353)) (node (lf 128107132035209) (lf 127554489745446) (lf 128107132035209) (lf 128107132035209)) (lf 2056427) (lf 81366075260948)) (node (node (lf 1342130966965354539) (lf 9224470996535902896148) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16174948559) (lf 9076897070334237114436) (lf 16174948559) (lf 16174948559)) (lf 140204444672215) (lf 1044909887320178696))) (node (node (node (lf 7379454317793297612932) (lf 1044912086343434252) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 65424633159703) (lf 1044925280483049498) (lf 65424633159703) (lf 65424633159703)) (lf 67626072694859) (lf 3260711)) (node (node (lf 221205) (lf 6272631653468280750094) (lf 221205) (lf 221205)) (node (lf 1613893) (lf 93469494558756) (lf 1613893) (lf 1613893)) (lf 1925315) (lf 3416479)) (node (node (lf 1026915284316102788) (lf 7305649324896429572116) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 129207314800843) (lf 108863060230186) (lf 129207314800843) (lf 129207314800843)) (lf 1080992568866095278) (lf 945849388893880362)) (node (node (lf 103915460010125) (lf 891802890870751254) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470512453668972429395) (lf 135253218738246) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 136905641238745) (lf 91268592222216))) (node (node (node (lf 1207006484530069517) (lf 8560172032700990390284) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416524441) (lf 11408850970) (lf 12416524441) (lf 12416524441)) (lf 1810525) (lf 3162439)) (node (node (lf 954862087250813060) (lf 9224254820455253835790) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1468220762757857351) (lf 9224281854147646013476) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1908967) (lf 7379409277394614468624)) (node (node (lf 26940786663461) (lf 8560054943508725055508) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 9003056036550084984874) (lf 112713566560397) (lf 112713566560397)) (lf 8255332435) (lf 9076437670186895654920)) (node (node (lf 11745452199) (lf 891806189405683734) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 9224480033421971603530) (lf 119311307530437) (lf 119311307530437)) (lf 1144052860663447738) (lf 9224254817156718952456))))) (node (node (node (node (node (lf 1138821) (lf 9076689871766028861448) (lf 1138821) (lf 1138821)) (node (lf 12819226791) (lf 1098971775351734294) (lf 12819226791) (lf 12819226791)) (node (lf 121510330785941) (lf 134154512400466) (lf 121510330785941) (lf 121510330785941)) (lf 1153060609204125884)) (node (node (lf 112710479093899) (lf 108861046964236) (lf 112710479093899) (lf 112710479093899)) (node (lf 12685107371) (lf 909834881834975258) (lf 12685107371) (lf 12685107371)) (lf 14832853205) (lf 3342663)) (node (node (lf 13745439023113) (lf 9076689875064563744782) (lf 13745439023113) (lf 13745439023113)) (node (lf 127008023060679) (lf 9003056033251550101540) (lf 127008023060679) (lf 127008023060679)) (lf 1892551) (lf 7600959357463881646096)) (node (node (lf 97318121824421) (lf 7453367392674450538516) (lf 97318121824421) (lf 97318121824421)) (node (lf 990906280989769868) (lf 137450362978346) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727597867061) (lf 6272559592575707807752))) (node (node (node (lf 7231862348606289805445) (lf 6272532573176966791180) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174686353) (lf 1107994367903711254) (lf 16174686353) (lf 16174686353)) (lf 65426781003799) (lf 3252619)) (node (node (lf 43433863553039) (lf 9224479999337111142412) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091061) (lf 1107996566926999578) (lf 16980091061) (lf 16980091061)) (lf 14967038159) (lf 3514795)) (node (node (lf 103914386137229) (lf 9076897040647423164430) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502125765) (lf 8560172046994641551398) (lf 119310502125765) (lf 119310502125765)) (lf 132506789159081) (lf 7600959365160463040542)) (node (node (lf 6789194545579406164104) (lf 115458653700116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14966972615) (lf 9224281871739832057924) (lf 14966972615) (lf 14966972615)) (lf 66528440377431) (lf 1044909887320145928))) (node (node (node (lf 110510650499207) (lf 909804095509020684) (lf 110510650499207) (lf 110510650499207)) (node (lf 12148056213) (lf 1126027458379579414) (lf 12148056213) (lf 12148056213)) (lf 14564384981) (lf 3490065)) (node (node (lf 97316511015053) (lf 1125977980355657742) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564861) (lf 6272640672762163413028) (lf 1564861) (lf 1564861)) (lf 1712289) (lf 3342709)) (node (node (lf 1351717) (lf 882786895388688404) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 7305793452179133595690) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772246187) (lf 1056790)) (node (node (lf 1053944579064430763) (lf 107756703137814) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16174948553) (lf 111063962566726) (lf 16174948553) (lf 16174948553)) (lf 140204310192311) (lf 6125057697579801018376))) (node (node (node (lf 13624254603) (lf 6272631652368769122316) (lf 13624254603) (lf 13624254603)) (node (lf 16577454263) (lf 882796790993436698) (lf 16577454263) (lf 16577454263)) (lf 138003542139091) (lf 3244331)) (node (node (lf 1220629) (lf 7305676343195658960910) (lf 1220629) (lf 1220629)) (node (lf 117111747322053) (lf 107763145932836) (lf 117111747322053) (lf 117111747322053)) (lf 16443547845) (lf 981891932693938220)) (node (node (lf 1324087980348211239) (lf 9224110708565712601108) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8634058123378647646346) (lf 8560199070791429079082) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1657395039200477232) (lf 630578716099051528)) (node (node (lf 846773498580074636) (lf 1107975676205760534) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119861130453186) (lf 9002956974950468698186) (lf 119861130453186) (lf 119861130453186)) (lf 9445854497302006923448) (lf 7748398197666958622728)))) (node (node (node (node (lf 1597579) (lf 9224281838754483224584) (lf 1597579) (lf 1597579)) (node (lf 3288719405) (lf 909834881834975254) (lf 3288719405) (lf 3288719405)) (node (lf 119311307415701) (lf 9224471030620763357266) (lf 119311307415701) (lf 119311307415701)) (lf 17114816735)) (node (node (lf 112710479126669) (lf 7748542315054057996300) (lf 112710479126669) (lf 112710479126669)) (node (lf 16845889723) (lf 1098986069003108378) (lf 16845889723) (lf 16845889723)) (lf 14832804045) (lf 3293515)) (node (node (lf 972865490711117960) (lf 9224281842053018107918) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8486430125394151096454) (lf 137449960325156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15503777959) (lf 6420223625954293252120)) (node (node (lf 97318121824393) (lf 9076680871163843870740) (lf 97318121824393) (lf 97318121824393)) (node (lf 52232104534087) (lf 7453376426261984362564) (lf 52232104534087) (lf 52232104534087)) (lf 139104933028021) (lf 81372987424776))) (node (node (node (lf 11208351879) (lf 6124985642184786214924) (lf 11208351879) (lf 11208351879)) (node (lf 1491124) (lf 13556596758) (lf 1491124) (lf 1491124)) (lf 135804250415315) (lf 3514795)) (node (node (lf 113809185431691) (lf 8559955861018387841038) (lf 113809185431691) (lf 113809185431691)) (node (lf 8523341879) (lf 1108000964973576218) (lf 8523341879) (lf 8523341879)) (lf 14966972575) (lf 3260771)) (node (node (lf 990895282853224596) (lf 882786895388655636) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 114912455614601) (lf 108862791794726) (lf 114912455614601) (lf 114912455614601)) (lf 9150634525732254580904) (lf 8043744278822639026216)) (node (node (lf 8560118009301034123400) (lf 9003056024455457079316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8191291231262545068174) (lf 9076743947946906239044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826975260759) (lf 1125974681820774408))) (node (node (node (lf 110510650499205) (lf 1098955282677153804) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702591025301) (lf 1108019656671526934) (lf 134702591025301) (lf 134702591025301)) (lf 14564368585) (lf 3227941)) (node (node (lf 114910844559503) (lf 891790796242763790) (lf 114910844559503) (lf 114910844559503)) (node (lf 1548465) (lf 91270471270436) (lf 1548465) (lf 1548465)) (lf 942187) (lf 3277175)) (node (node (lf 160532187676709) (lf 9932324884) (lf 160532187676709) (lf 160532187676709)) (node (lf 1486237360290627659) (lf 107763548586026) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16174932143) (lf 1318938)) (node (node (lf 1417261) (lf 213014) (lf 1417261) (lf 1417261)) (node (lf 63227757764691) (lf 115462009143366) (lf 63227757764691) (lf 63227757764691)) (lf 1144050110474928310) (lf 8560027915313891016712))) (node (node (node (lf 909820592747806859) (lf 91268860657676) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12416639157) (lf 11140382746) (lf 12416639157) (lf 12416639157)) (lf 138003676356811) (lf 3350935)) (node (node (lf 46732801155093) (lf 9224137726864941989902) (lf 46732801155093) (lf 46732801155093)) (node (lf 8412670172896167502018) (lf 7748524313849688014884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892455) (lf 1080981571400237142)) (node (node (lf 100617059377319) (lf 7748380189865518874644) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688581) (lf 9224281857446180896810) (lf 51132458688581) (lf 51132458688581)) (lf 132506789224625) (lf 7305541231908302716936)) (node (node (lf 97318524510351) (lf 945847186716147734) (lf 97318524510351) (lf 97318524510351)) (node (lf 46734814781461) (lf 9003056054142271029322) (lf 46734814781461) (lf 46734814781461)) (lf 114248139087094465260372026) (lf 9076563770976462258184)))) (node (node (node (node (lf 11074084997) (lf 9076743914961557405704) (lf 11074084997) (lf 11074084997)) (node (lf 11879702697) (lf 1098986069003108374) (lf 11879702697) (lf 11879702697)) (node (lf 9003002018649834406084) (lf 137454523727976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1056895)) (node (node (lf 7526974222789667537028) (lf 9224317869750525509644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4094074925) (lf 945864778902454298) (lf 4094074925) (lf 4094074925)) (lf 14832738461) (lf 3391829)) (node (node (lf 3959660571) (lf 9076743918260092289038) (lf 3959660571) (lf 3959660571)) (node (lf 44535120453701) (lf 7231889380094826070054) (lf 44535120453701) (lf 44535120453701)) (lf 13282160193960348811304) (lf 6862900449926877265948)) (node (node (lf 128104447402121) (lf 8560181044298291658772) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448519) (lf 9002902928456405270596) (lf 14027448519) (lf 14027448519)) (lf 139104664461525) (lf 74768535699464))) (node (node (node (lf 1122313) (lf 81373255860236) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 1044950569250865174) (lf 64324987297813) (lf 64324987297813)) (lf 135804653068487) (lf 3326217)) (node (node (lf 7600842263877932630150) (lf 765690004797308942) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 17114325179) (lf 1108013059601661978) (lf 17114325179) (lf 17114325179)) (lf 1827033) (lf 3211625)) (node (node (lf 122058542678175) (lf 1044916484389912596) (lf 122058542678175) (lf 122058542678175)) (node (lf 114912455598217) (lf 8560235097389424853030) (lf 114912455598217) (lf 114912455598217)) (lf 8255266891) (lf 9150485876150976970798)) (node (node (lf 58827026571307) (lf 135249863294996) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583965201) (lf 9224416979728653418564) (lf 7583965201) (lf 7583965201)) (lf 113039213253971786519593014) (lf 882780298318921736))) (node (node (node (lf 6198790635083801870468) (lf 882782497342177292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1499191) (lf 882795691481792538) (lf 1499191) (lf 1499191)) (lf 14564270233) (lf 3162407)) (node (node (lf 7674638256168252850312) (lf 1098956382188814350) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1630403) (lf 7305676355290286866468) (lf 1630403) (lf 1630403)) (lf 1876163) (lf 3219847)) (node (node (lf 125906229502117) (lf 6125057704176870785044) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 7453376411968333201450) (lf 120410416455883) (lf 120410416455883)) (lf 17114456239) (lf 137447141023770)) (node (node (lf 103915460059301) (lf 747687700647411734) (lf 103915460059301) (lf 103915460059301)) (node (lf 63228026216531) (lf 127556637229126) (lf 63228026216531) (lf 63228026216531)) (lf 136905775456473) (lf 9224110701968642834440))) (node (node (node (lf 42334217707533) (lf 8560054939110678544396) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 891806189405683738) (lf 12416622761) (lf 12416622761)) (lf 1126021967399051466) (lf 3227973)) (node (node (lf 810733705035423876) (lf 107761669537806) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8412670172895966150788) (lf 7748542328248197529636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986798663) (lf 6346382602065745772560)) (node (node (lf 1035927981128999046) (lf 9224119715764967358484) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912724082885) (lf 9076743933653255077930) (lf 114912724082885) (lf 114912724082885)) (lf 7852679251) (lf 7305550239107557474312)) (node (node (lf 11879702671) (lf 1107976775717404694) (lf 11879702671) (lf 11879702671)) (node (lf 64327672045637) (lf 135253487173706) (lf 64327672045637) (lf 64327672045637)) (lf 140204578660539) (lf 8560172030501967134728)))) (node (node (node (node (lf 13221601413) (lf 137448081276936) (lf 13221601413) (lf 13221601413)) (node (lf 11879686289) (lf 945864778902454294) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 137455329034356) (lf 1761367) (lf 1761367)) (lf 2105593)) (node (node (lf 7527046286980976582788) (lf 134149814779916) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685107357) (lf 1107994367903711258) (lf 12685107357) (lf 12685107357)) (lf 14967070935) (lf 3408225)) (node (node (lf 6107389979) (lf 9224416950041839468558) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964745) (lf 8560054953404329705510) (lf 48933166964745) (lf 48933166964745)) (lf 136904835899593) (lf 7822338307344378200092)) (node (node (lf 128105521160357) (lf 7748542319452104507412) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893198023) (lf 8560199085085080240196) (lf 13893198023) (lf 13893198023)) (lf 1135043461982617780) (lf 882780298318888968))) (node (node (node (lf 40134926082057) (lf 738667307118805004) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443187381) (lf 1126015363751493654) (lf 16443187381) (lf 16443187381)) (lf 1108007568621101254) (lf 3211535)) (node (node (lf 9346855575561) (lf 1044913185855029262) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819226783) (lf 16778215450) (lf 12819226783) (lf 12819226783)) (lf 1810649) (lf 3457393)) (node (node (lf 1319071) (lf 1125981278890541076) (lf 1319071) (lf 1319071)) (node (lf 128107668906121) (lf 9076843010646034153510) (lf 128107668906121) (lf 128107668906121)) (lf 1925323) (lf 81372517711892)) (node (node (lf 1342130966965370923) (lf 9224480003735157653524) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14027448465) (lf 9224471022924181962820) (lf 14027448465) (lf 14027448465)) (lf 140204444672183) (lf 9127018504))) (node (node (node (lf 7379454317793767399558) (lf 9395453964) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416639143) (lf 11006148634) (lf 12416639143) (lf 12416639143)) (lf 50033349713947) (lf 3309863)) (node (node (lf 679957) (lf 8560027918612425900046) (lf 679957) (lf 679957)) (node (lf 46734412161093) (lf 9076563786369625047076) (lf 46734412161093) (lf 46734412161093)) (lf 128658297356482) (lf 3506559)) (node (node (lf 1026919682362613892) (lf 8560027921910960783380) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 120410416439435) (lf 9002902914162754109482) (lf 120410416439435) (lf 120410416439435)) (lf 1144046262452601006) (lf 11408850977)) (node (node (lf 846773498580123812) (lf 909817289648668694) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120410953392339) (lf 137452242026566) (lf 120410953392339) (lf 120410953392339)) (lf 136905641238713) (lf 9224119709167897591816))) (node (node (node (lf 1207006484530167821) (lf 107761535320076) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622825) (lf 1098971775351734298) (lf 16711622825) (lf 16711622825)) (lf 6241869853) (lf 3211591)) (node (node (lf 954862087519248516) (lf 7453376396575170412558) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1468229558850879559) (lf 115459727441956) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 16577798375) (lf 6420223621556246741008)) (node (node (lf 22542605918217) (lf 93468420816916) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 9076843012845057409066) (lf 121509793849485) (lf 121509793849485)) (lf 2007157) (lf 666607513118081032)) (node (node (lf 105015105904783) (lf 909820588183601174) (lf 105015105904783) (lf 105015105904783)) (node (lf 134704738771155) (lf 127557442535506) (lf 134704738771155) (lf 134704738771155)) (lf 1135045110511911098) (lf 7453376393276635529224))))) (node (node (node (node (node (lf 1597573) (lf 111059801817096) (lf 1597573) (lf 1597573)) (node (lf 11745419407) (lf 1107978974740693014) (lf 11745419407) (lf 11745419407)) (node (lf 134704470319301) (lf 135254024044626) (lf 134704470319301) (lf 134704470319301)) (lf 2089087)) (node (node (lf 95117487743109) (lf 9002902897670079692812) (lf 95117487743109) (lf 95117487743109)) (node (lf 16845873339) (lf 945863679390810138) (lf 16845873339) (lf 16845873339)) (lf 14832853197) (lf 3162443)) (node (node (lf 101715094446217) (lf 111060204470286) (lf 101715094446217) (lf 101715094446217)) (node (lf 127008023109831) (lf 9076843009546522525732) (lf 127008023109831) (lf 127008023109831)) (lf 1892519) (lf 7822338300747308433424)) (node (node (lf 101716168335525) (lf 8560172037099036901396) (lf 101716168335525) (lf 101716168335525)) (node (lf 990906280989720716) (lf 9076897056040585953322) (lf 990906280989720716) (lf 990906280989720716)) (lf 66528305913909) (lf 7231790284410349322248))) (node (node (node (lf 9597689991) (lf 78074720927756) (lf 9597689991) (lf 9597689991)) (node (lf 8855234388183685070992) (lf 1126008766681628694) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 65426780905495) (lf 3318163)) (node (node (lf 43433863667727) (lf 666610811652964366) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684992669) (lf 1044950569250865178) (lf 12684992669) (lf 12684992669)) (lf 17114587351) (lf 3162467)) (node (node (lf 121506572181645) (lf 81365605466132) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595147973) (lf 107763280150566) (lf 128106595147973) (lf 128106595147973)) (lf 9150666052579048063176) (lf 7379481348182792060968)) (node (node (lf 8560118009301034123428) (lf 9002956945263654748180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439662223) (lf 8560235113882099269700) (lf 122609439662223) (lf 122609439662223)) (lf 66528440377399) (lf 9126985736))) (node (node (node (lf 92919001325703) (lf 945832893064855564) (lf 92919001325703) (lf 92919001325703)) (node (lf 16443154597) (lf 16375513110) (lf 16443154597) (lf 16443154597)) (lf 14564384969) (lf 3473693)) (node (node (lf 114908697059469) (lf 738668406630465550) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564857) (lf 7231871364596804927524) (lf 1564857) (lf 1564857)) (lf 9445732885817342951584) (lf 3162487)) (node (node (lf 29140078370853) (lf 891794094777647124) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443753096) (lf 7453367404769078444074) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17114734827) (lf 2105366)) (node (node (lf 1053937981860438154) (lf 108856348983318) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027399313) (lf 9076707920249398837318) (lf 14027399313) (lf 14027399313)) (lf 1144050661371723990) (lf 6272631650169745866760))) (node (node (node (lf 11476787339) (lf 90169349013516) (lf 11476787339) (lf 11476787339)) (node (lf 16577388711) (lf 891803990382395418) (lf 16577388711) (lf 16577388711)) (lf 138003542139083) (lf 3309867)) (node (node (lf 5704458261) (lf 7453250295785603809294) (lf 5704458261) (lf 5704458261)) (node (lf 125907840344261) (lf 9002893903664964468772) (lf 125907840344261) (lf 125907840344261)) (lf 16443547813) (lf 963877534318641198)) (node (node (lf 1324114368627277863) (lf 6272640663966070390804) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 8634058124478159274122) (lf 111062083518506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175145169) (lf 630578716367486984)) (node (node (lf 1433647) (lf 765703198936973334) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 9076743951245441122378) (lf 1744981) (lf 1744981)) (lf 9445854496202495295672) (lf 8560054936911655288840)))) (node (node (node (node (lf 106661890015364) (lf 8560235080896750436360) (lf 106661890015364) (lf 106661890015364)) (node (lf 7583703087) (lf 945863679390810134) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771093) (lf 9224480037820018114642) (lf 134704738771093) (lf 134704738771093)) (lf 17114816703)) (node (node (lf 112711552868493) (lf 111060070252556) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001528610987) (lf 1107993268392067098) (lf 138001528610987) (lf 138001528610987)) (lf 16980353237) (lf 3342667)) (node (node (lf 972878685320454292) (lf 8560235084195285319694) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8486466154191170060422) (lf 9076897052742051069988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1908841) (lf 7600815246673852039192)) (node (node (lf 128104984289447) (lf 9224254823753788719124) (lf 128104984289447) (lf 128104984289447)) (node (lf 43435743043599) (lf 7748524331441874059332) (lf 43435743043599) (lf 43435743043599)) (lf 136905641205973) (lf 9002677715489687502856))) (node (node (node (lf 13355835527) (lf 7231790286609372577804) (lf 13355835527) (lf 13355835527)) (node (lf 1523892) (lf 1098989367538040854) (lf 1523892) (lf 1523892)) (lf 122609976631495) (lf 3178761)) (node (node (lf 96217938927759) (lf 81373390077966) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819325111) (lf 1126015363751493658) (lf 12819325111) (lf 12819325111)) (lf 17114587295) (lf 3309923)) (node (node (lf 990895282853224588) (lf 891794094777614356) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128107668906183) (lf 111061815083046) (lf 128107668906183) (lf 128107668906183)) (lf 9150666052579047833768) (lf 9150566937645734903848)) (node (node (lf 8560118009301034107016) (lf 9076843000750429503508) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465229) (lf 9224317900536851087428) (lf 5436465229) (lf 5436465229)) (lf 65428660084791) (lf 738665108095582216))) (node (node (node (lf 92919001391241) (lf 1107962482066112524) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915996881045) (lf 1126034055449444374) (lf 103915996881045) (lf 103915996881045)) (lf 16711885013) (lf 3260709)) (node (node (lf 97316510998665) (lf 945833992576516110) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515697) (lf 9076545771971115532324) (lf 1515697) (lf 1515697)) (lf 194621209395302) (lf 3309943)) (node (node (lf 99517413531813) (lf 1098959680723697684) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486246156383649867) (lf 9002893906963499352106) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 17114685615) (lf 2105370)) (node (node (lf 24741897609229) (lf 134148203429910) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 9002956972751445442630) (lf 5839167571) (lf 5839167571)) (lf 2039929) (lf 90169080578056))) (node (node (node (lf 1155085) (lf 9076545758776975998988) (lf 1155085) (lf 1155085)) (node (lf 12416639145) (lf 1098969576328445978) (lf 12416639145) (lf 12416639145)) (lf 138003407855819) (lf 3506497)) (node (node (lf 99516339658901) (lf 7453367389375915655182) (lf 99516339658901) (lf 99516339658901)) (node (lf 7822338331541218279556) (lf 108862657576996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7986815079) (lf 5829855753602429288464)) (node (node (lf 100616656707719) (lf 8560036929110215540756) (lf 100616656707719) (lf 100616656707719)) (node (lf 42336231399437) (lf 8560235099588448108586) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011328954544) (lf 7748263089678137262088)) (node (node (lf 11879702699) (lf 1044926379994693654) (lf 11879702699) (lf 11879702699)) (node (lf 64327135158293) (lf 9076843030437243453514) (lf 64327135158293) (lf 64327135158293)) (lf 139105067163867) (lf 9224137723566407106568)))) (node (node (node (node (lf 13221568645) (lf 9224317867551502254088) (lf 13221568645) (lf 13221568645)) (node (lf 11879702673) (lf 1107993268392067094) (lf 11879702673) (lf 11879702673)) (node (lf 8117540287063797563540) (lf 9224471042715391262824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1056881)) (node (node (lf 7527046280383705464964) (lf 127552744914956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094074909) (lf 1044943972181000218) (lf 4094074909) (lf 4094074909)) (lf 16980353181) (lf 3424597)) (node (node (lf 6107144219) (lf 9224317870850037137422) (lf 6107144219) (lf 6107144219)) (node (lf 48933166964805) (lf 7305676356389798494246) (lf 48933166964805) (lf 48933166964805)) (lf 13282196222757367775272) (lf 7600770212876601507868)) (node (node (lf 97318121808009) (lf 108861583835156) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858267791) (lf 9076689904751377694788) (lf 114912858267791) (lf 114912858267791)) (lf 139104664461493) (lf 738665108095549448))) (node (node (node (lf 22541666230281) (lf 9002677717688710758412) (lf 22541666230281) (lf 22541666230281)) (node (lf 11363716799950966136852) (lf 14093533206) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 999917878962176198) (lf 3178765)) (node (node (lf 7600842271574581174410) (lf 882783596853772302) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819292335) (lf 1126027458379579418) (lf 12819292335) (lf 12819292335)) (lf 1827025) (lf 3309929)) (node (node (lf 999903581619609742) (lf 9932292116) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502109321) (lf 115459861659686) (lf 119310502109321) (lf 119310502109321)) (lf 8255266859) (lf 9372062982216054931510)) (node (node (lf 1342104577880981547) (lf 137448886583316) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027448525) (lf 134153572876356) (lf 14027448525) (lf 14027448525)) (lf 113038991888536552793096246) (lf 891787497707880456))) (node (node (node (lf 7379382255801213173892) (lf 891789696731136012) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 65424767508519) (lf 891802890870751258) (lf 65424767508519) (lf 65424767508519)) (lf 16711884953) (lf 3211559)) (node (node (lf 7674638256168252833928) (lf 1107963581577773070) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1663171) (lf 7453250307880231714852) (lf 1663171) (lf 1663171)) (lf 1925351) (lf 3244411)) (node (node (lf 810742502202318980) (lf 6272631656766815633428) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 113813212455051) (lf 7748524317148222898218) (lf 113813212455051) (lf 113813212455051)) (lf 1144046262452797646) (lf 137447611514906)) (node (node (lf 95119232770189) (lf 765702099425329174) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 9076843028238220197958) (lf 6107619411) (lf 6107619411)) (lf 136905775456441) (lf 6272640657369000624136))) (node (node (node (lf 42334217805837) (lf 93467883945996) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622745) (lf 945849385739436058) (lf 12416622745) (lf 12416622745)) (lf 1126020867820241098) (lf 3293509)) (node (node (lf 954848893111279748) (lf 9002893891570336563214) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1630279) (lf 111061680865316) (lf 1630279) (lf 1630279)) (lf 7986798631) (lf 7822122127965194256400)) (node (node (lf 1035927981531652230) (lf 7453250299084138692628) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 9224317886243199926314) (lf 114912724082829) (lf 114912724082829)) (lf 8255365235) (lf 7748272096877392019464)) (node (node (lf 105015105904807) (lf 1125991174495322134) (lf 105015105904807) (lf 105015105904807)) (node (lf 64327135043605) (lf 137452510462026) (lf 64327135043605) (lf 64327135043605)) (lf 138004481663163) (lf 107761266884616)))) (node (node (node (node (lf 11074183301) (lf 9076897037348888281096) (lf 11074183301) (lf 11074183301)) (node (lf 16174686381) (lf 1044943972181000214) (lf 16174686381) (lf 16174686381)) (node (lf 65426915254343) (lf 137455463252086) (lf 65426915254343) (lf 65426915254343)) (lf 2105585)) (node (node (lf 1171471) (lf 137448349712396) (lf 1171471) (lf 1171471)) (node (lf 16980091067) (lf 1126008766681628698) (lf 16980091067) (lf 16980091067)) (lf 14967070927) (lf 3440993)) (node (node (lf 1286173) (lf 134149948997646) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 93469628776486) (lf 57729259986953) (lf 57729259986953)) (lf 136904835899561) (lf 7379454321087469649950)) (node (node (lf 128104447385737) (lf 111060607123476) (lf 128104447385737) (lf 128104447385737)) (node (lf 113813078204559) (lf 111063828348996) (lf 113813078204559) (lf 113813078204559)) (lf 1117027413064843444) (lf 891787497707847688))) (node (node (node (lf 1188989886728896521) (lf 747674506507763724) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12685058213) (lf 15570108438) (lf 12685058213) (lf 12685058213)) (lf 1108007568553951430) (lf 3293455)) (node (node (lf 82209907429036952849072140) (lf 9529638926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325167) (lf 1108019656671526938) (lf 17114325167) (lf 17114325167)) (lf 1810641) (lf 3506545)) (node (node (lf 1319069) (lf 738671705165348884) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443769540) (lf 134151559610406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1925291) (lf 93461307203606)) (node (node (lf 102816082665643) (lf 90162369609750) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432137) (lf 9224480030123436720196) (lf 14027432137) (lf 14027432137)) (lf 136905775440087) (lf 1098953083653931016))) (node (node (node (lf 7379454317793767399556) (lf 1098955282677186572) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16577405111) (lf 1098968476816801818) (lf 16577405111) (lf 16577405111)) (lf 67626072694811) (lf 3326247)) (node (node (lf 221207) (lf 90169483231246) (lf 221207) (lf 221207)) (node (lf 178125984563269) (lf 9224137738959569895460) (lf 178125984563269) (lf 178125984563269)) (lf 16443580645) (lf 963877532305375248)) (node (node (lf 1026919682631049348) (lf 90169885884436) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634058124478226456770) (lf 9076689890457726533674) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1144046262184165550) (lf 11409563690)) (node (node (lf 792728653582860428) (lf 945846087204503574) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 981902380739748034) (lf 9224480031222948347974) (lf 981902380739748034) (lf 981902380739748034)) (lf 9445854497302812360920) (lf 7231889363602151653384))) (node (node (node (lf 86321394720907) (lf 9002893890470824935436) (lf 86321394720907) (lf 86321394720907)) (node (lf 16711622809) (lf 1107978974740693018) (lf 16711622809) (lf 16711622809)) (lf 6241820749) (lf 3227975)) (node (node (lf 5838675991) (lf 7748524301755060109326) (lf 5838675991) (lf 5838675991)) (node (lf 1468229559387750471) (lf 9002956954059747770404) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 15638257863) (lf 7600815242275805528080)) (node (node (lf 57727112241189) (lf 9002776801278559600660) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 9224416965435002257450) (lf 114912724033677) (lf 114912724033677)) (lf 68727597867123) (lf 666607513386516488)) (node (node (lf 12819226795) (lf 945849385739436054) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 9003056058540317540434) (lf 119311307530389) (lf 119311307530389)) (lf 1144052309766652090) (lf 7748524298456525225992))))) (node (node (node (node (node (lf 1138823) (lf 9002920909869565952008) (lf 1138823) (lf 1138823)) (node (lf 12819226767) (lf 1125993373518610454) (lf 12819226767) (lf 12819226767)) (node (lf 117112149942421) (lf 137453047332946) (lf 117112149942421) (lf 117112149942421)) (lf 14093889002893577273406)) (node (node (lf 112709673787525) (lf 9076689873965052117004) (lf 112709673787525) (lf 112709673787525)) (node (lf 138001394393259) (lf 1044942872669356058) (lf 138001394393259) (lf 138001394393259)) (lf 16980353243) (lf 3195211)) (node (node (lf 119307280490633) (lf 9002920913168100835342) (lf 119307280490633) (lf 119307280490633)) (node (lf 8486466157489772093634) (lf 9224416962136467374116) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16577781959) (lf 6420178589958019465240)) (node (node (lf 92919941079177) (lf 107762072190996) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 9224471008630530801706) (lf 1695823) (lf 1695823)) (lf 13724936103172250681396) (lf 7748299118475156291592))) (node (node (node (lf 11208302727) (lf 666609712141336588) (lf 11208302727) (lf 11208302727)) (node (lf 12550856885) (lf 945866977925742614) (lf 12550856885) (lf 12550856885)) (lf 103367511432038939215151126) (lf 3350935)) (node (node (lf 1216014783430770703) (lf 666610811921399822) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16980091053) (lf 14093533210) (lf 16980091053) (lf 16980091053)) (lf 14967038111) (lf 3195235)) (node (node (lf 121508719730837) (lf 738671705165316116) (lf 121508719730837) (lf 121508719730837)) (node (lf 110514274869385) (lf 9076680881059448520742) (lf 110514274869385) (lf 110514274869385)) (lf 9150666052579048063144) (lf 7600959370658021179432)) (node (node (lf 8560081976655523119240) (lf 9224317874148572020756) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893165199) (lf 115461874925636) (lf 13893165199) (lf 13893165199)) (lf 69827109511223) (lf 1098953083653898248))) (node (node (node (lf 110511187370119) (lf 1044912086343401484) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443154581) (lf 16509747222) (lf 16443154581) (lf 16443154581)) (lf 16711885015) (lf 3178789)) (node (node (lf 97316511015049) (lf 747675606019424270) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564849) (lf 7453232293481722200100) (lf 1564849) (lf 1564849)) (lf 876647) (lf 3211639)) (node (node (lf 160531650773029) (lf 945837291111399444) (lf 160531650773029) (lf 160531650773029)) (node (lf 1663051) (lf 7748515309948968140842) (lf 1663051) (lf 1663051)) (lf 16175161551) (lf 93461307203610)) (node (node (lf 1053944578930204810) (lf 115454224056342) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16174948497) (lf 9224281872839343685702) (lf 16174948497) (lf 16174948497)) (lf 1144050661371723958) (lf 7231862342004387381256))) (node (node (node (lf 13624270987) (lf 6272640659568023879692) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287311014) (lf 945847186716147738) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 122610245066955) (lf 3326251)) (node (node (lf 5704491029) (lf 8560054940210190172174) (lf 5704491029) (lf 5704491029)) (node (lf 125908377247941) (lf 9076680879959936892964) (lf 125908377247941) (lf 125908377247941)) (lf 15369543845) (lf 981891933230809140)) (node (node (lf 1324114369164148775) (lf 7231871355800711905300) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1679437) (lf 9002920928561263624234) (lf 1679437) (lf 1679437)) (lf 16175145137) (lf 6124949611188743929864)) (node (node (lf 25841409253391) (lf 882796790993436694) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045651) (lf 9224317903835385970762) (lf 64327672045651) (lf 64327672045651)) (lf 2056315) (lf 93467615510536)))) (node (node (node (node (lf 9463472261) (lf 115457848393736) (lf 9463472261) (lf 9463472261)) (node (lf 7583703057) (lf 1044942872669356054) (lf 7583703057) (lf 7583703057)) (node (lf 121510330671253) (lf 134155988795496) (lf 121510330671253) (lf 121510330671253)) (lf 17114783967)) (node (node (lf 112711552966797) (lf 8560235083095773691916) (lf 112711552966797) (lf 112711552966797)) (node (lf 16845856939) (lf 1126007667169984538) (lf 16845856939) (lf 16845856939)) (lf 14832803997) (lf 3277139)) (node (node (lf 972878685320454280) (lf 115458251046926) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8486466157489704943750) (lf 9224471005331995918372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13282196226605860044872) (lf 7379481339386699038744)) (node (node (lf 101716168335497) (lf 7453376399873705295892) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300615) (lf 8560181070686570725444) (lf 114912858300615) (lf 114912858300615)) (lf 136905641205941) (lf 9076464691784659927048))) (node (node (node (lf 13356032135) (lf 7748299120674179547148) (lf 13356032135) (lf 13356032135)) (node (lf 1523894) (lf 1107996566926999574) (lf 1523894) (lf 1523894)) (lf 135804653068499) (lf 3211529)) (node (node (lf 6420178585566483398790) (lf 9224038647673139658766) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819325103) (lf 15570108442) (lf 12819325103) (lf 12819325103)) (lf 106390194915959185433296928) (lf 3342691)) (node (node (lf 17044242358287) (lf 909808493555531796) (lf 17044242358287) (lf 17044242358287)) (node (lf 128106595147913) (lf 9076707902657212792870) (lf 128106595147913) (lf 128106595147913)) (lf 9150666052578913616040) (lf 9150485875051465343020)) (node (node (lf 1400875) (lf 9224416953340374351892) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 127556503011396) (lf 7583965261) (lf 7583965261)) (lf 69826975031351) (lf 747672307484540936))) (node (node (node (lf 110511187435657) (lf 738667307118837772) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702322458773) (lf 1126035154961088534) (lf 134702322458773) (lf 134702322458773)) (lf 14564368537) (lf 3309861)) (node (node (lf 114908697043081) (lf 1044913185855062030) (lf 114908697043081) (lf 114908697043081)) (node (lf 9445588753034933305504) (lf 9224119724561060380708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1892581) (lf 3449251)) (node (node (lf 99517145063557) (lf 1107966880112656404) (lf 99517145063557) (lf 99517145063557)) (node (lf 1486246157188956235) (lf 9076680883258471776298) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 17114652847) (lf 134148203487258)) (node (node (lf 97318390292645) (lf 135247849275414) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 9076743949046417866822) (lf 6107603027) (lf 6107603027)) (lf 66528440393833) (lf 9002749773083725561864))) (node (node (node (lf 24740957921293) (lf 7231889365801174908940) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639129) (lf 1107976775717404698) (lf 12416639129) (lf 12416639129)) (lf 999920078253867210) (lf 3178821)) (node (node (lf 117110136316053) (lf 7748515294555805351950) (lf 117110136316053) (lf 117110136316053)) (node (lf 8412634141899923931268) (lf 9076689887159191650340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274567) (lf 6420151563962208682000)) (node (node (lf 1035927981531660455) (lf 91269397528596) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535388872717) (lf 115460130095146) (lf 44535388872717) (lf 44535388872717)) (lf 7986913395) (lf 9076428662987640897544)) (node (node (lf 97318524477583) (lf 11140382742) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327403610181) (lf 9224416983027188301898) (lf 64327403610181) (lf 64327403610181)) (lf 139105067032763) (lf 7305793433487435923464)))) (node (node (node (node (lf 10000375941) (lf 9224416946743304585224) (lf 10000375941) (lf 10000375941)) (node (lf 16174686383) (lf 1126007667169984534) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406036) (lf 9224480049914646020200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105599)) (node (node (lf 7527046286980976582794) (lf 9076842996352382992396) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12685107381) (lf 13288128538) (lf 12685107381) (lf 12685107381)) (lf 6376054863) (lf 3424599)) (node (node (lf 3959676955) (lf 127552879132686) (lf 3959676955) (lf 3959676955)) (node (lf 57729259987013) (lf 7453250308979743342630) (lf 57729259987013) (lf 57729259987013)) (lf 132506789388489) (lf 7822194192156302082076)) (node (node (lf 128104984289445) (lf 9076689878363098628116) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027448463) (lf 9224263857341322543172) (lf 14027448463) (lf 14027448463)) (lf 1135043461982748884) (lf 747672307484508168))) (node (node (node (lf 40133852274697) (lf 9224038646573628030988) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416622757) (lf 1098993765584617494) (lf 12416622757) (lf 12416622757)) (lf 1108007568621101266) (lf 3244301)) (node (node (lf 7600842271574581174406) (lf 891790796242731022) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819292319) (lf 16375513114) (lf 12819292319) (lf 12819292319)) (lf 2105567) (lf 3342697)) (node (node (lf 270365) (lf 1098959680723664916) (lf 270365) (lf 270365)) (node (lf 128106595131529) (lf 9076743931454231822374) (lf 128106595131529) (lf 128106595131529)) (lf 7181262891) (lf 945833995731091470)) (node (node (lf 1342130966160048171) (lf 9076897043945958047764) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14027448521) (lf 137452107808836) (lf 14027448521) (lf 14027448521)) (lf 113039213249465437307715638) (lf 945830694041632776))) (node (node (node (lf 7379454313395251101828) (lf 945832893064888332) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 65425170161703) (lf 945846087204503578) (lf 65425170161703) (lf 65425170161703)) (lf 1794139) (lf 3227943)) (node (node (lf 188437) (lf 1125977980355690510) (lf 188437) (lf 188437)) (node (lf 1728707) (lf 8560054952304818077732) (lf 1728707) (lf 1728707)) (lf 1892547) (lf 3342715)) (node (node (lf 1026919682631073957) (lf 7231862348601457147924) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 129207314784459) (lf 8560181056392919564330) (lf 129207314784459) (lf 129207314784459)) (lf 1144046262452797614) (lf 945849385739436065)) (node (node (lf 97318390243469) (lf 882795691481792534) (lf 97318390243469) (lf 97318390243469)) (node (lf 7718264915) (lf 134153707094086) (lf 7718264915) (lf 7718264915)) (lf 136905775325369) (lf 7231871349203642138632))) (node (node (node (lf 1206988891270283277) (lf 9076563773175485513740) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16711622837) (lf 1044928579017981978) (lf 16711622837) (lf 16711622837)) (lf 1126021967331868874) (lf 3342661)) (node (node (lf 954862087519273109) (lf 9076680867865308987406) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 47834058006599) (lf 9076707901557701165092) (lf 47834058006599) (lf 47834058006599)) (lf 6912794663) (lf 6198817656675055681552)) (node (node (lf 1384489) (lf 7748398204264028389396) (lf 1384489) (lf 1384489)) (node (lf 121509793849541) (lf 127554758180906) (lf 121509793849541) (lf 121509793849541)) (lf 7986896979) (lf 9002650693891923230728)) (node (node (lf 96218744414351) (lf 882798990016725014) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400632852) (lf 9076897073632771997770) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144052860663447770) (lf 9076680864566774104072)))) (node (node (node (node (lf 13221666949) (lf 9224470989938833129480) (lf 13221666949) (lf 13221666949)) (node (lf 11879653521) (lf 13288128534) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003847) (lf 9224480056511715786868) (lf 65426781003847) (lf 65426781003847)) (lf 3187075)) (node (node (lf 25840603766799) (lf 9076897039547911536652) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058221) (lf 13556596762) (lf 12685058221) (lf 12685058221)) (lf 17114587355) (lf 3473761)) (node (node (lf 15944730714125) (lf 135249460641806) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259970569) (lf 9076563787469136674854) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803273) (lf 7379481342685233922078)) (node (node (lf 128104984289417) (lf 9076707892761608142868) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972619) (lf 9002920942854914785348) (lf 14966972619) (lf 14966972619)) (lf 1135041811574325428) (lf 909801896485765128))) (node (node (node (lf 1188989886728962057) (lf 882782497342144524) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12685058197) (lf 1099005860212703254) (lf 12685058197) (lf 12685058197)) (lf 5973385289) (lf 3408145)) (node (node (lf 82209907429036952849072136) (lf 1098956382188781582) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325151) (lf 1126034055449444378) (lf 17114325151) (lf 17114325151)) (lf 1810593) (lf 3178869)) (node (node (lf 1319065) (lf 747678904554307604) (lf 1319065) (lf 1319065)) (node (lf 8560226109437932765320) (lf 135251071254566) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846250187) (lf 270358)) (node (node (lf 96218878664843) (lf 91262015455254) (lf 96218878664843) (lf 96218878664843)) (node (lf 16174948557) (lf 7748542346939895201862) (lf 16174948557) (lf 16174948557)) (lf 136905775308983) (lf 1107960283042889736))) (node (node (node (lf 9597722763) (lf 1107962482066145292) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 1107975676205760538) (lf 135802102669479) (lf 135802102669479)) (lf 67626072629275) (lf 3162411)) (node (node (lf 679959) (lf 91268994875406) (lf 679959) (lf 679959)) (node (lf 178126521434181) (lf 7748515306650433257508) (lf 178126521434181) (lf 178126521434181)) (lf 15638241477) (lf 981891932425502760)) (node (node (lf 1368103) (lf 9002749779680795328532) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 9224263843047671382058) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1144042963649282222) (lf 1108000964973576225)) (node (node (lf 846773498580123788) (lf 1044925280483049494) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 117661972979906) (lf 8560235117180634153034) (lf 117661972979906) (lf 117661972979906)) (lf 9445854497302812360888) (lf 7305676339897124077576))) (node (node (node (lf 95117487743115) (lf 9076680866765797359628) (lf 95117487743115) (lf 95117487743115)) (node (lf 1531963) (lf 1125993373518610458) (lf 1531963) (lf 1531963)) (lf 8389369941) (lf 3260743)) (node (node (lf 5838921751) (lf 108861181181966) (lf 5838921751) (lf 5838921751)) (node (lf 1468229559387799623) (lf 9224317882944665042980) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 15638257831) (lf 7822194185559232315408)) (node (node (lf 57727112241161) (lf 9076563777573532024852) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 134151828045866) (lf 121509793800333) (lf 121509793800333)) (lf 66528306159669) (lf 6051198663690790535176)) (node (node (lf 11745452175) (lf 1044928579017981974) (lf 11745452175) (lf 11745452175)) (node (lf 121510330785989) (lf 9076843034835289964626) (lf 121510330785989) (lf 121510330785989)) (lf 1153060609606975676) (lf 108860778528776))))))
set_option maxRecDepth 524288 in
private def p26914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18542b146338cd618ca31cc6990c7118c634c86308d2f1b3c34b46958d9e1a52358c6b90d8118de36486368d5b1b4c359462f8da618ba34fc6d10d7d1a7636886b0899b1ab426644af8d3e12ba34dc69d095d19b634d84ae858319b41604c5d85a2317205fc139017d1c2624e87089a1713dc0b44d078282342a682c1411a0d33ee09f8cfa85e300841784cf985323412652c01319f11c4616887108c330b4465240d582820352069c14101a504ae09e812a85df0b4417740d182820342094c13d025104b609e812c86c30b541b04133827604ca176c2d105d90bce16882f287bf0b5c1ef43dd85ae0f7230bc537069d0bae16882ea861b0b4c186430985a60c22185c2d306150f8616b83e086bb0b541ae436585aa0d92085c13f0215043609f810c86bf0b541af436385aa0d8a301c6190c05179630d85e48bc7186c2f145e18c3617822efc61b0bbd177630d85dc826b04ec09a46118c2e1842300c6190c0117fe30c85fe99ab0b4466a4c8980d232226a0c503074e34fe016830e9a7b05f40b34d3b8a6614d45b24c4b8a6613cc20f8459189534e61f282de9a6f0bec69ac67b0c9134ce2ae81468d4b1a942664cf3803e003261ac06519e51896312835108ae30d41f1c2d707c530d620d8c349a63311c1a84d2f83ee00ac0ba4d2d99860bea695c31705bd34a666082dc9a4f019405c4d2587d20b7a31ec6990c79344627b8d109a47109417f4d218b9e16d268fc17f02cd347617f85b50cfe1b2e35c86ca9a3700a40064d19804e003268bc08503c5191e0a5855d899a157432346818d0205a268acc230ce130be33782e08dab117c62845eb8bd630bc36a46d78cc60bfa333c6670bd619ac36b46ab8d561332689cc6102cd344663881688d5f1abc26646a78d4e1332687c267045d343618b82dc9867090c62d405d899a30cc17d405b80ba000402d45938b26136a685c21b01a10d0608280f8867f0cfc26083408e130ed43844d09877a12142624d07878a0342106c20d0ac534160de861c9a07086c0ef4cd5802a137c66a4d01896212d41c14cff888a128c1db84c48d4300743504cfd85ae10241f04cfb8892043267cc025018e065402b4cf789ee19740b34cf587060bb2679c1f7039133361928ccc8d7b005c030800c8d47005c07c46438d7a1a8c3214cf180220032677c4dd19db13ec26d4ceb85a6005419382ee99d313f41a24ce789c6136a672c2810371338e281855499c3019400642f189ce0bc266fc0670019333626f85248c83019c66646298c52190266ec06900191c4600f87108d8f1b4c363407f80fe003266dc4e50b313366031800c99af13940ad4cd5866e0bba65cccb9029130e60328c3899a7003c0064cd198661332667c28f0bf130a62668c2906993336015800c8d770b7465c81468a5f18a435d452d8a5e133c2964ccb833a0562664c0170019331e27b8cc585fa330e16f8cc1988219e2616cc2d037132fe65e82e08c3f187c323814a997b19dc328814a997731dc0b34cb98c9e19d634c8674996f142c26d41a5829a0692337c4cd0cde157636886a48ab7157426a855a996b14042aa4cb38a060c3a621c36d188532c601e8c6f8ca618b6368862c8cbb197463782fc995f08cc0a54cad8c2e12a42624cab8a421792187c2d3061d1c4626f82f28e0f04f414d82ad059d1a86270815a8147028c05087068c3b08440ef456d85a20edc24e87110d4213141a9844b05e512e630e83c30ad912de25b84b9059d1cc630e856c8e23120c24282f28e130d4c1d5409f8e12027c38846a1876e1a84262472386a60e0a38fc7230146028438f47238e46027c39846d985a20bc2350c32307551a4e36c86928c5718ac35084ae995312cc1d54ca789760d12652c4df05e1328e1458261045d32862a084da993f13fc26d4c9d853e08641674c9b89ce0e02084c13f0211326629c8c8e99030b446404c97889e324264ac53712f5313e62781b89927122c20c410f827e114c0874c91827e043a098c13b056204c232ac4cd0caa0592647c50309b5323629e8c8b8a02136a644c2d50a860d92643c6090a02172a642c541051e0722641c53909b50c1e16983069903101c1f04c7f85a20c941834c6d89ca136a2e4c5010b911a0663682fa8cc71a6434046238c46198a63ec1e7037531ee0b28c79829231de62c865298bb017c62e46278c4e199a63ac53706a2313c0dd4c738c4e1972638c65d05fe31be31386828c771b4c31d4c6d8d021a6432d4c6b802a30e2628cc5109991a2636486888ca3189c3284c6980c6006c1bc809898cf052c632cc590cbd1a4634c86908d1f1ae43474c63864a1492630c4cd0cab195436986a698bf05f40a44c5d8036003262dc01d01f5316636886468c6b1b4431a4c57803e101c07d4c558c4a0d3a614cc290d11314e060802500be02ca628c6ad0d160d42621c34f18860b72627c6650d171a6434546258d16133431286ac989b017c016800c98970d44624c2ff188f19ec3434c45869e0b84621c68518831b4433746218cc2188432a8164987f09640b34c3d823e01ea61dc05f187300940064c3780be003261ac4cd05fe30ce353867b8da619ea331c663037130ae2668c2b037530c63648662984f13dc6134c2f8c461aa635484cc985b1334615c66318531b243544c2782d230963308c238da61952610c5090b8d) (q (ReplayFast.packedGroup 6 0x17126adc5570abe356c0b84ee188da0d8a76fc2b1094204ca68bc21b1a2d16a6611867b05fa16a40b34edd854a04aa76dc5bf1bed3b6622385e29daf14e476ac4f91b513b4e14f829904593b362528ecc9da302dc767c4a7056e04ca766c2b90b861842765c22301a93a0e0bf85151d06059a764c123002e03ca763c4550bc93b1623683e09d8701840e282af038d3b06242848b07c13afe25d8125080603ec07a8275192138d629d806306f60d823a2c7451c69376e3a28dda9bc71d146f14e078e8a381a6e3c7451b8d34263a28d0899ff1d1467f456d8e8a15b2309c7450c251c1e3a28706898b1d1426242cf8e8a0b3a75ec367070e0d8275dc54309b53ae629d84da9d6f188c0a5461f8462187a65cccb905bd3ad61c382fa9d670de466a4eb1873a0d92322c38300360e02314c6290c893abe0bf81649d5b00840ac4eab850206ea754c42504b233da753c4f702c9348e2798d229d4b15d426645838afa160c3528ea398b20522614c36d18513a8601781729d3f19d416f4e9d85c20d9c04c474d89de0bea02ec31700b91d163a280dd0e9918f60dd863d014d3a6e03481c69d3301a40e44e9780c60de41b04e95880e0f7a749c02f06193a4616b8c829d17004c7454e8f8d3e1a92746c17d02c93a2e0c381589d1308cc0a44e87839a32ba742cc410cbd3a0e63986b69d03052c73fc2531cfb08c41154cd38052334a73dc5cf0b6139e609780a6997b32f416e4e778cc60bea333c667037534862b78d209ceb15cc1f483d89ce700a41864e71805233c26a6cd4d037139be33782de9cdb14dc6144e6b9976051a734c6a70d5a1452733c2fb1ccb18cc3414e6380563172730c1871cb9397e61881ba9cbb009c0b84d33839a34ca694c3171a520bea02ec4ef00b9396e13885e29cb304a409682a101f1395e2478e55853604b2729c48308e5394601082ee9c9f0a940ef4e4d805e05d2725c44b08860c1a288c5cf0a21392610a80d49c8f279c06b89669c8b129421b4e4390a2017c4634df187ca37c2720c243045938fe20d8e3d87ca0f7a71dc82d01ae20fa71cca6301ba279a71bc133017138d614f8211059d38ce281830a9c6317f42fc84871bf538be2e785149c5b115c30b45878b9e161a715c3bf0e6138a611e8d709c4f001426d46598d96196270bc4ff1c2d389646483190ee1388e0e581b89c430e341a64e1f86321ee270ec41f05f9386e24583829c330ee41854e1389fa384a70bc18902e13856122822a986f006461b4e1389c20b4c6414e1189c2067419785289c1f106c2db4d9384b2364a706c4cf0615382e27e830a9b370cdc6cd4e098a3215624ecc0dd13b1255e06e89d68137255c06b89d6812f026c00180969c0f0f841ef84291b8d38161c98da2916b037445a4e0381ba2a02700c5fd0bee0a743014dff82d614b26fec0dd141137ee15186029bf3152c2964df784e217826facdf106a137ce1c98329061537c622b83e09bdf10041f049dd81ba2772369c38d0da5188e311864a9bdb2a9406e8a328da71b4c17d441d89ea0c5420e82fc9bd71aa426686890cea37a61a78de788ae0f846f2c3e505c1378e194832d1b8e0f8c1f0842d080213126f0c5b71abb07946ae4ddf89be0c941774ddd88060f826edc40707be0f8417684290642371a6ecc5031b01375e0dc827f0459353e3328c310cea1a2c35482dd069a13ac6a748ab9176035c455496993d2035c4b44dd589fa362a6e9c41b07bd37461a88db9883636e26e7c27b0bc1373616b8dcb8a72372627c84da9b8f118c23484c49b8b11141ef4dc384b21a626e0c48d07c136fe27a84ed164536f61ff83e0966713d42768b329b7710141ef4db988ae0f8a1e7c6a9099a1a2433a83ce9b6f037c4de4db598820b726d9c31106151b5e1c686d69b6314e46734daf81be28226d6c4ff03e236ae0c681709b53137426d463d8c7a19926d3c02f1b19369600a83270db1368e190830a9b4313f4192830a9b3f05ec0a34d9d81be27a26cdc0150c3136661da82ee9b2f0e0c1754d8d89fa36326cac0df13ad364e27a81689b230c441f286189b1f079c0b44d8d864a0c326c5c5391b01362629c8d829b0f14a4292827b1b0b111c2f04d8389f2360616884df09b535fe18883e50db135f613f8253045d0f3e17083cf069d1b6e0f381b68c0f1b6c3034d7b863a0bf26bcc31f0f6935de0c381549aeb173c2c44d7386220bf26b8c285045935be1e080d29adb115407c4d6b849a05726b4c0df1391359e30585549acb14140f88d63830605c26b0c38d1a45357e118859c9ab70ee46ad4d5d8c0a157a6adc2210e6135660c081469aaf037c50e4d5581be03844e44d53840a05c26a8c2a70c05353e18883870615353663281469a9707942b085589a930b440064ce785a2339a6a3c5cf1a8b1a9c36385b49a8714e4169850318d934f60708d1d81be26fa67ac2531957090c11546db8c561b6a4f8c0df13e13276273802105e51b4e1a6831106ce0bba368c3270052015235cc1b904fe1ae2367c1b90c8e1afe13f86be8d9309ac13346c181be27b235fc23104591ae6116823102951ace1c682fe895f158c29784ae8d3313c469e468189e63472051c2d119e9027e051809e8cd713dc340420d8c2a08321a0c0110681186e30d8caa8c2709cc64e4121826e0482303c6130c0d02f609c80bc8ac7) (ReplayFast.packedGroup 6 0x3b9c1b24fe1889a0f7a7efc48309893f762e68ee29fb700a4197830c9fb3037c45f4fd78cc619d41a44fd59a2a0b7a1e6c3cd05bd23ae299853711d53f4e27783171cdd0dee1bd84c49fa33c241b24fcf917a3f3606e88d09f970c5c4864fc99922043c7e3c449060d3f1606f88b0992f03cc64b80fa9f87097411544af83a207b40e24139827212ba7aec02d1e51199e29a86669e5b140c7ae4f0189ca3c02741c4f11d053c1e0348f2c9d7f0c8478345a989e616a273dc0171d7d161e2b785868a2313b42884d758ade35d26edc4ed1cf5083e00f8dda817b083c05e4fb589e63ed221ec26d08793f0629c8c8a9d1b13c47464d2189da348270ec4f31c39186e27d861a9f5300ac7d441a989c6007c20886d8834f06a416681a6828314f40a04f7d8a723df27dfc26f02193c167828f269dc314fc7704f2189c23c82779c0651de53bc60328ef09e1707e47854fbd89ee0bf2708c4fd1c2137ce2818df2996f150c65b4591889a164209dc06702753c7e2858f1e9edf13f47b74e938a163a4a7aac13f1ea93b1e13e8ec69db7111c76d4ecb878e3b2a7a2c2b31e893a662a18e989ca3139c7284ebb85aa3aea7ddc5a90a293ee618f82de9f6f0eec0684cb780d20d8a321c48d0c01158e1698cb688ef3dcc11543b385063e2a05ec3b3017a190c2b1447588ee12c423a4fb5884a0bf27d9c6090bf93e860328fa09f6310c41f14dfb87423e1265ac57518a1158e1078562895f083c1d984ae8d2f10141f0461b89ba1744292458b88b23152261c5390bf512fe34983f6896f15042fd44278d361a5c21344358b1a179209ec2650456099429c86091f6214142e38c8704ee130c7d985f70516126c09e84b70b1e136c16a800905ae11bc0ba84bf03e20b3a09ec49b04ee111c282817302de0004004802f03e2136c21a82cf0b1e0f6c2f2813d09c20942261c5050a7218241328fb305163ec42e3858b096e05bc0f882cf097e37ea25bc50504ca18242e38c87088e179429c8fb305163ec4793851d0c36063426d8cb5059e12dc16a82d309860eaa7d9c265045d3ec61428f75054608a27d7c4f702cd3eb6244812a9dbb122476e4fab850608b209bc1cd028d01de09b813900ed3ea60fb81709f4f14f42ac4fa5891204b278ec5431e39164613b85910bc93e8e10d80d49f4314f40ff81c89f3f32cc7848e329f3b13cc17f4f9b861a0edc1874eb789963ada7ccccc305f13e5e1b183b506c93e5611e822c9f2700541764f91890a0e0a739c3271ce53e3e1f280fa9f1b004c61c4f8b83f607ac1674f8984d608ba674c4b3096a0c3c67483089f0f14fc7004f01855a05747808cd69dcf0ed476083e31dce0f821a4c4c705ba0d2417d4f858a760d92178c2d105e13e0e1458263045d30ee0078c3a9f0313ec6c04f7f89fa0c9426f85289efb182465a41418a0a07e42ac413b828204ec016839d01613dee63b8146989f17442cc46178c2e14dc6274f7989ba174429540eb9882316416f80eb02913dde2e385458a8a14927bac2850bf13dce139826b02e53d8627683f5063e173c16f8f610a293dc612186a0816f0c6475440b5816a001c05b4f6f865e00a41854f6d80a601641e28d069ed708ac0f0c297045d07760ee82cb03c110f616682c904d6077c0aa4439887a12cc21c436986d20dac34d4efd84da084c0b581aa826b1b1c2db4131826a04c41174135856e3bf409a84a107c53da626a817502e608ac11782af042609cc12082ce9ecf112c221830c9ecb142c017847508e61274216830e9ec7075c0ec82ce9ec319d435a4f5f80ce0e741b04f5d861e15642ad85391d99386625c8e190e61354e01585051aa53d6e27f85289eb314ec1d083609eaf111c2ee4f55830e004c01384e109fe385c0ad8e8b1ea705cc15a826b0e893d46273815a857f0afc25681349e9f121c300414f8002053c0b84ca7877a329c1c24f4d838a000c0038f4d02e1356e2828d5a9e9b133c0ac4f4b8c02167a0dec1cf03793d260e381c903a6073c0fa82ce837f06242708003000e05640df8e16837b074c27f818909c206f470b816f00020ab40ad826b059d3d1e1dc854b038a073c3984f45893e17cc3084f438a860af41598e989e83150c15a82ad1d313cfe2548f3d8572184279dc5551e73157c10b87309e6f150c78e8c8906160c3c784c49b1e113cd61b682dc9e6707940e24f318a7a0712797c5030ab13cb62a18e9b038a0abc10982ce9e570c7c16e4f2987c60f84221843a9dd300bc7744f238026061c7914f278056141410281749e4b122c2624ec9849a3b22791c159053e056a790c18909fe056400081729e3f00bc1874f1d80d20d826bbc0131aed3c6e2e385cb1e33111c2f24f178c6619da726c50b1c993c56081803e9dd73bac28a4f0580ca07dc015853d0a0a3c1461a4f1388da0f8a788c1c905320712787c1e9044208740b8800703893c360c98e5c9e1714f4282855e9e1311146844f0786ee0c8c2624f0582e23c0e0e282ad1e0309b477c4eff83923be40e24efd856e129c09a4e9b8a863a6a77dc6631ddd3be610c8299059d3bde1fa82de9de300ac7784ef586020eaa09fc141027e009c009818700a53bce0a0813b1de307dc0574eef89e60bf209ec13d027e03d2776c4ef062e144c17d8eeb8cc61ad2774c50b06153b9e2218ee589461312771c5010c12))) (q (q (ReplayFast.packedGroup 6 0x3392861c02b218535ae00e8d6aa0e70b5c65050498a0a4122811c01d20e53c4629e8f109d5714d47554fe98a82408a257c061095d1b4600a86d09fb714ec7f44f0589fa3f6a779cf0500563bca881c00f0182009402b4fc785aa00b466f445388a63f1a880c32d1a11337616a8cdc989b0b4c62650ff80c63e7a87ec1f90a0a05c287dc53717853d1e7a3855688df11bc2fc50f9805e142c8618d5321ef088470c50f5809241b2879cecd1ab543c668a8fb8a1df0e141af50ed82fa39aa659c39b196543ae0ab814f02b130d60158ef318693d4e2708f529bf313fc6fc500b89fe064c8054e7185a639c2874cc91097604b2873c01302b5439603281c6986b019461a4005800a00247a9413b80ce0e74016813a8c830b543204d3f873a34fa83ec317028f051c331867520f9438e18b817d19ed43862e6852a9d3f0c5c74f8146a1bf14ec6454f5389fe3d4a86ec53516b1051e327865b028d2f1e86e8bc70a6e2d7a86ec5350a662d4a86dc45d08b62f1a86ccc73028d435e211865897cf0f141a24b758a6e14cc5034aff86da21aa579caf30a662bfa5b0cbe716c214cc5ba4be78a6a14dc5f34d3ba1aa34ec5c150d58a6a14dc5fa44338a0e10ca30bc36d039a185a83cc23120f21672869ce5b0b3943465608577216d433e85c8577149d176619685d90a4904ee185813b061d3f4609680f69abf17346af4f238a7e0d926b5c1d31ad504fe09f8f229e2f17442ce413b82760e747e88f5e9e2b0c7c0bf8fb91e2e3c52866c1d502b9432e2e885c4a193117c1a750c788363502791cf231cc2061c745817302b6084415a8f73059d43161d38f6e9ea7385c0c4815b1ea60562861c3a7040a3cb479350c18b3e165c85fc2771db140de29f90369f3f14ec7cf50bd86220c2285dc53f09b542e651c8575147542de5558575155942d657584e1179142ce1198d74a16328f427089e0a15f297c2708ab29e732374272891c9a730c4469c4e45a0de3ce472250ad863e3c5283bc4c51b8e10041ee43a5874a0e54262446f890e11ba219c43307460c3a0a3c17d028d41062ca85f8854f0a9c2fc5037a06e11ac23290409bf337e47ed4ed19a820e9c1028f271aa642b483b8ed0a15b35041d382051e4e354c7688051061540de1b2903706c542ae15a8208824f049c07b4d279dbe349a2f2c2710bc942a615881329a630e3469886b2a14f2e742738af4a0d33df479c8569097123c683484e111e1429657a84e517e1297652e84e12149297652c84dd14b942962728ab0a1472b642728b7ea13f427c51e50a197d2138457a46958d2a0fda84fc4dd1489427606f8a2aa1373ad4629504f89de413a847d08f14b5426657184e31611425e60184e515f512ae2558132a12b42545d484df17f9425626e84e31749424e55784dd156d42460be8136a11f139c544508d92ba139c4c34f7b82fa3dec746508b840a356a844c0531a0a0162843c3eb07d226c2842c21d0e6123c683484e7175d236e46d84e711e1420e56b84e7169142060d58154a0ff14d4585507d85f63af4686507b87f60f7282bc38720ad41e62e68514828f051c7998e8ca0ef087c836507581820242839c19904920552838c231029141be26884cf1e753c0e0be8fae986b134426781f71a5e3ea47818c349c13134426782051c12354a836c17102ea09b40d6506b82fa3a22834cae309be2c02833c31905f5419633d8eb4a0c70cd47c9506186323bda82fc6511d1135ee2778d7aa0ab0fd46014e6789de0c747339054a0bb19cc344834aa0b7085416750598302040c18f8fb91e2e00fa82bc1e518a53ce626884cf0c123ce47be5055863a060478a505388420bfa15dc2bb026541461328f26a09f0fac18b82df1982108417e504d84b605d2825c8f50ae623ba824c1f902e90426084810d08a6015a20ac4430829411e0488095092604aa76dc49d1ca537e60178f6f032639740b98edb1bf14116188841b1d25410e05e8512a083018c1bd84c5071e0d8281fc4d319a540f610e8223012940ee2688289045e0ad40e4503985060a7c0e3503787320dea6b7c0911ade026281ac29f03b501f600380170892111407a807d00a940ce13b85e4921709d4475c44919212396475890b0a6a2392818c8c301ae22ba817c8ad205b035c45e502b84ca05ba814c1f102dd409e0fc816ea04b05f418b81491a6a3ef2811c28f038d408646b80dd11853e26128828f1f11407e06e88bc83db07b4167501d856a1d127fbcff7203722a406b88b8a033033c04a437b86ea0dea80bc399085a33a280ac3191ddd39361568e4ca023133c8084e4d855e3932809c29b025540462148f6707bd315622f8c549dcb0d947cb8ee4883312c42598418a01f12f42608418a01b18242fb500b804e05ca092c0170806049407d4df9860237e2804c3df07c6120c20c500788520cb474950058532025a801c565077a14b2788c1f91e2140060fc81709f3f0e6c1b28f9f06c13ffe132822a9ffb0c6416f4ffb8906122c1b14ff982fa1962717c4f502fa38ba7fbc0db11593fd629b83509fe7241429b88e88cb313d412c81670cb234827f6c4d1099e3fb27f8c42907bd3fbe233843a9fdb0cb428b84c5093e15527f5c3171f793fa6031839106ea0d827f3c2df198238727f2c319198d3f8e147822c9e67072c7994ee79e8a0f8a770c46d1dc2) (ReplayFast.packedGroup 6 0xed419882eea337128c17783b51e493b6e1ef8edb07c5332e202910a80ff00a4169800f1996067403f90d1865e00a402b50b7a1a215e485b463d83ce18f2885d10b07bd466627b8c711d4d465e1db83c31ef9393623284c48e8308bc1158e4d052e0b3a1d7c741075d44763a0911ca2171d048854d038e82340a0f6c74103d93c963a08f2488171d042054f018e823c0288cc74122313b963a08ee4995b1d04656511b8e82446a642c74119092e663a08b98a22b1d0488a4f518e823d42880c741220100163a080049ea71d047a950778e8241da1d2c741074940de3a090369dc31d04770437b8e820dea7f6c7411fd943fe3a090fe9f3f1d047cf43b38e820eca7b1c7411ec53d263a08f489f171d047c54f098e823c227b4c7411ed106f63a081bc9dff1d0477f4f078e823c1a77cc7411df13afe3a08ebe9e6f1d0479b47458e821d12107c741041d378e3a08de29c0f1d047034dc78e82371a684c7411a1133fe3a08cfe8adb1d042b646138e82184a262c74109890b3e3a082cea32b0fa4622451b9c6208b221ac7410906133c2628b99093a172c8c9830704e2146c21a4fdf8e82133c187849d1f360f7c8088fde9bf70dcc6fd8e0d80060d82174c74105d237ec1b0836505c644541834d078e820ba46fd8da118fe001c6834dfb86420dcc1b082ef000e3832683d11506c90ba600182e906c114be0338dfa811b02347d140d181a2341c2974c7f89fa31fa8c9c5070b893ab62738eaca323005466f518d89a236ec20283e10bea17b48c6822ea31f001c02a505399a2414a8c6c5bf0b2d332e0098ccaa3171024123859ea31305dc09b51878ca241c27acc0671eb11d2e0088cde8e831d043a55185870e02d273bc1cd0c47188c09b4c67871a39da36dcc670db51d0606e8740a30707e4798518184fe3ada8bfc28f1f4145f6147822ea2f714f46c1472582f6052238bc0010db1197668584f70cb91c2e32d8fae8dff073487646fb8e4a1bec01b870a8cff19fc3658d2080e31c5c03886fea2d345a463e5179839a3ada8bbc6870d1a308c8bac6271afb363c6be8c7ca2e714dc698517185d20f8230cc3250c31351e2768d469eef14047bb516f831213fc0b7516d8a6e06da8b5c6db22d330946c74039807600e437751678cc2308c0b14c9985a632628b2c1e71ef5458e2a785f8a2c30964735515f8a0e136a66fc2d519bd323e0f38ea68df31c0405286f8881f0b4c647440b8816103c2624cdf804a337a67dc2b3052109e613c8cfaa2bb08dc115515b897a0d0a8acc4df0a55455e25184369adb11346b651558822138c2ce5013891e404a8a9c24509ca16728a8c317198943ae1b68c4485630ac4875514f889204327a8c0211ea23be40ae41e184ca07847ff502b8a1240aa6e0c3e307c2110c251843a8bff17fc30184631b813f8621d900882db00040b681549e333b647ff8591048a3c641ef4ed98bc63b647f0417382e6084c0ba514d804e00bc19f514b831607bc72e5149805e07c40b882211e59451e14e91458bfe3d3c6f78600a287155c1d18610a2830a74148513f84ea08aa224c449089e0f7a077c44f01dd416e610912b2067111c819501d843e0352665c4e119953c06221848d0989116e22d8bd108be2a4a22dc45b08b22a72776c5c304cd393e10980529a070ad482d48eb855a099a334c2a50112340a2c2c2a50112161425e812c8b0b0224683452f842a0712111c3c704450ebe1228f0084d30864727421b8436087c0aa42358b9e0c7c741420d84de23aa0b2c17d09e20c5c30a8eed05f634b41d786790d06316434e8c73029214540b38165052609a42c280e9046a19a4297820c9fd305fc18e8ea89ac707bc6b14c8584d63fa480e8c84a073134403090391f5544f612e8239045544ee3188675007e0b7c080913987ca03e289bc4dd08120f841ef8f170936444c21d4c6f9a3e05fc63790aca26b03cc07c848f02593d8627e84da9e2b0fd478a4c7782fe3d825ccc483093e1312541c17b029231dc75340ef81de04320f6c1fd03d911765418b9908b611745d14b99975a117c5cc4a83951e2a1422c8a82a267098409941f58a8601a414481f503913d460108f509dcb3fec7725131890a0d4c239512f80d2150c0e24fc3846e3f0a896c48508e5055e12284e502ad449689284749e9b07a47a6512b84ca14242e55129845e1b26364822ca24f10e421b84450615449623884851e39448e10d808903c544862af855b09f21cc2875c2b7045d3d360c18f4c895702bc25580b2892b1254096412b891e04aa7a6c1cf1e9a135426890ea8447088c068511f85120a3c3084f4d839e07a47a6511d800209141158f019e0208b2075c62d02f603ac01f511b87be0004271910aa2330ad410b82cea22f0624270815b0002152470b4d678a060e8c6b34ee588863b92806c53920194456241844309361312885d10b0db1444e6b6859ca2230db41a74cad9f2e32b41b2510f84d609c42cc510d89de0bf2885c2f31e120f82884c49f07c53c9636c82ef08863c92883c31706913cce0bd8d9f1e660592882c25302c5335e1278cd6a1db13c48764ed189ca13845bc4d298a063b4203ec44300f918562778d288273185409c50bb85aa42ea09fc027027d176627e85d89dc314fc7704ddb8ade376a002c4e10009313e26e8c4e9a3f13c468f4ce58a6a)) (q (ReplayFast.packedGroup 6 0x17be2f78f4e989331241a546c3846635d40be905f0d8549ce1b984c4a4bf497c720461b89e205f465d44a18002000c24e84a1017114ae2e884d109aa186c2958221034549c62bc86a4a22b0d7488a830ea4df08ac0bac175045d43be23384b509620f8c25190ee9d4b13cc7524dfb871e37ea936c317198105d60b981751ee6471a935c4df23493bbe11f8d7099830b7c6608eeea4d3019c770526787c60f84932c42d24c70ffc2624e8f8ade3a3c6ba5261803e139c92fc243243b48741154edd81263b7404a525d8a7632cc2818007060e47341b051b98bde46e2662c4c91989330e18b8cc31fd5496e8e9859ca4b3101400d84e32215495e267859c86ab0f7c21683e1000e40441aa84610642131292ac56f0fd1494e18b8ebd1fd53c9626f830d0616467426f8f24a2af0c348ab830aa2e3138c20282eb22e21b62928c3111f79471629991c487270e8c1c9524f8a660e348e2524d848e08aa39ec0df0e7942ae29c8f7d0abe085c855524b84863904006822b09a648728b3c1e722ce31f2924c247248708b4115827f04a645a2918c123192d3c7e40285370fcd3ab6756915d048608b41158c97055a487414d8707099e15347a6815502e2075c30e4ead84863ffa70ec49b08e535b61018d5b057205d2656cf6302d9199e6b685dc84bf14240c2825f02dd154e18b8e1c8a9b099c0c182ce88bb0b1c13081aa857b18148ae81e5057a48c413f81f90aa615340f882cf238e0a1414c8d770cce09948e7816b1d9a001430883e302ae3ab40aa8f1f096212cc001801d195a490c22e9247980649162bc8577183d490e22e856f0ae215cc606497792ee2eec2bc8ba892ef15c42b98bac8ccf457491881f1238e08aa22ecd3b08ba199c07080d912ed199e5508a7488bb06ec3328675248611743335243936a490606d80d9155948fe91c923d9286035c4e1523b81ba282a91cc0dd01c2283291bc0dd13f948d606f80db124948ce0708a1aa4630af48ae81f11f2a0b3a550c0df1381117622e8aa12357038477bc0d901ba24c2550caa11af20b7c77b91aaa45f271406b8944a2bb096c8ae4ca9898232a2758c0671d610d5600380030db20bb42678355061548b6000922b8a0e10c4914c3e307be489e1878f9b093a120c7b384c4a44b10c4804503780c640da911c1cf059e0acc15e81c8a44311442f04f2589463c9264fc4df002a3c146cd8ceb1ede110c24584a3233a13122b6c32509fa137c218830d060e000430c856d07c500162708005193d3d861698f60a43f018c770521d855a05740ad826d1df1432e27d90caa437453c2278fbf227d486616182cb041147ce2b791f2a3cf14048f35217871a0bea307c1cb204511c626884cf06c20d9471584850aaa3d1430785f308e148561478e9b845a3a6c117520b9b1a368419284a32415484e1f083df08c210ac262521189c6167c00f822d1e8347ac07d4e6989da15bc2e78e689e6f140c1cd8f369d3709ac74c8e9b1e821d1262ac53318a9483e2858ea099af007466b520d8c1214e47be8f3b0ad238aa69bc31d1a6e3562310c62118f9482e00f82ef0db20ed42055209892603d2903ccd10e9904e6277831702713996732803e95232a4403188549c3f0c643dd4d799af20c5c70f4d799af22a52902c0691dc1480e2368c80997732ec0a4520189e629028ffc55923c6338a8fed1f7099947ee1c68624a3f313c45ea51f78cc619d417e8ebd883638f416f447d871a1852220c6630cea0bec75e82dc8273196c32986630c6219d434e82fb221a00f401f82dd05be14542898497088211f409c40c5818a024a7efcfdf07c547d65178431143147be18b91ef1a19396672c80f4a3e713cc26650f383f243cc82451f1899a0c74331910ca3df33048864fd18d463f42820c4d1044e41028f6c49d00021c2417683b707560f7c2308cfe9dcb0f8c77283e09c1f157c18786051c1d47ae14e8494a3d3088413682cea3cf182429c8556895b12b4899516d888a0c048b651e5851617f415c822e8133001c0008098a3c70af430851e186ba0d7c268800305e536161cd853b1bf6140c1ff83f905d21314003842d1965318e26f861918c63dfc000827b1b0a36328efc445098947761568ef8a3b708ac156822c869b193c34586490cf61acc263834c875f0ebc70a51d988120f7a8ebd1a914b547562688596a3a709f422a8c90a3a3011c08751cf84ca3d128e6c48b077a1312046c3c10119401614d9004a3972bb45ac8883839a220a391c3b50e45472621783e2a38f0a5c15782ce8b1715e42c551c58af2116462851c38a0a41328e0c90b01e933a60178df3200e131421683a319d144e6000814905be08c489c51bf87f213126c3c4d109aa361a669c4d919a545b61db8342984b13cc2bb8cd11c3905a60b48c2522d9446e202911aa37b0eec80e51bb876e13128dcc3db0b3d46de0708792a36b128c252855ea36713dc5114dc5889637121c9c393098946c621684c4a35f08742ac51ad81c22502843c987210e268a8d5c3e9128d2a865508aa908b22afa8d4c85b039a29e234dc6950d35469e4da80d91575469600f8407221536662858f1f1f361274262456d893a120c1fc83a5098a15b46cc4e5f9cbe19ca8d1cb3922a313bc8a851a181ae25ba253c4a1094e0f8a0c7c18b031e0b3a8cfc4a508753ece29c8fb2a33b) (ReplayFast.packedGroup 6 0x3ab26ccc02f1b3119fe12c84250cfe3faa8c3ce830a2a094c35b918704554c5e29993158d4a1abc62c8c7326270524988ce7f02cd4c3e2ba85330d5d4c360808652858708b4117912904d60b0c128530b88ce11848df83dea61305f427881e70ca9049e11f8403024d383e70781e51b2534d68198d351af53f9e1f48fe6a60f13bc0c0831d1dd635ea982c027253d03f607e803e907b20ac06b883ca6071824729530189a2450c2fb52ff9f1e1a0a97ec5710a6a1a9295dd2bb04554bee26980131a314be6730818701514bde00392dea5eb094c73552f388920cec02c4d37a2720b7a0b2c1651a6d4bc606d8890a5df035c42452ed9092035c41952eb885a100426252d787c2137411685e925ad494e0be8f8f22721a0c92952e981ba2122973c84901ba216a682c17d04b232ea10ad295257102a6003800300b2014c05482151a0915162688544a197127c8658418a3d30b0c16582850a7249f28a1c5ff054635c286fcfb3201a0a142ff4f3f848e437a139c26504e632340049048861f3b341874eff89a2133c1678fed03e205c48f4914284e707e4268826520564124115822f04e6001c1448efe861f3cfc187525188364942972cdbb0d2e4b8e20d84571a614b86001824301f208b472b80f2a5bf10c47ef52dd8a6e1ae60e686b8a5b7193c32d8f32a0cf13dc83352d9801e33627c7cc730ca23e3a84fce7f1f5d424e84980dd213d4b5e1ef822b0b3609c42df8ed8a5ab139426e824719fa476495f8e55045608b424d84490bd210ec2df859aa5a7006c1be82eca5a3133c93752cf84da09cc1155099858e4262046c0690a5e3d641d08fa103fe3b7c798808d01694b360ea9182a597063c72e52c984de44fa963c4f518c2363a66cc2d519b14b162688265223e4b0e0e1861304594b062708bd2a57f101c20484e89c030a2489e82ce8e8342a405a447789a238020b9c02f02e611dc3a052bd87363fb295dc609190e3f042c785c6a57335c4115825b059d49f611785fb045a0a8c13582ce833f067c167525d87f610ac1ee524b8a7e339a922c32308520c32911c3791eb143661cf84c4a133087c25544238846351a722cc030ae2301a1bfc37f05d91c3e29a853717451c06267830b061e11143809127232e3912380c4b51c891bee84c846f89ca2ed2219c65121b100e626884330c1211bc7d940358df600e438080350e1d47068e080faa43b11842624fab847e3eaa2ccc5990b3e113472d521182fe0c7c89d520d8ae23152905c0dd14e905d61328174a3bb0c740bf84f3239b1ab47dd511382f632ea680c4851a0211ca77ac4a31de936662418f671b313a860c48ea09ee348741164607803a13841218e411ee208ac303815c8497092c1a05033830205222c7c58f20653dde2688f76881b10348894d478ade351a8cec39b24b94556280920c9adb14146b6454d84da15328a4c1d3244534de2778d368b1714cc2c5505b84ca416a670c02d19c1069610c81a4a2630074925445d858a1172207c53f081d437e2089210869b0e341a64d99805e366278cd15d1e313d462738f509fdb14148a44d29805634a27cac57324893c5e26f920a8e4712143914f0d89be4672702c2d521bd35d62818e049acf14e46b34d638056358a690c24722a9127624e91308eaf0a0c7ca413f802604fa39ec4dd1e2d181e13691dc8bdf0e9c93e45e9853a17ba2c3c44b239912be27f8f0c893314f4257447f8e7a1d5a1d8c3291fd90aae2b78d211aea13b42e785110b0e376c28a83b108fe0aac21f82ff0d4a12642f486069d4f174426e859705463c5a5ccc44b08620ca48658b9907c5399618e817f1cca35ea658ccb11d4d33ce1688cf29e4b13f479252b7888e131295ac5431d2d2cc629b8b309d5f13c475748dd87820e0c1c080870db1022e0458384904b23740e68824a567073447443c7872e0f1c05852b18772157a386c445078a1312058c0b107521c322dcc5b908754abe1da8558a55b25740e68832878f0f1c2aa47279b8e0f8a386c39709891bf639386fd006e1c32955cd790f654aa62fd849f0bf11bc615787448ddf121424d84c48ddb0854167409f813e1bc437680a50ddd4a9e06c89c2926324c4952c0d9138d4a8e06e8aaa8fe71f1c3f9817d0fad4a862838431060d3bee77d8ea4a53f3ffc132850902e9164611583df0b92172c27d8590a53b182467d529b893610ec25d8472a53345f4642cc851fc54a5e18c8fbca38347041ef5295847609041675293801e3132948c95d01ae2782947c0dd13c14a364f0928b81ba296a72ac247045a102467e80f70d46122472a528981be2782943c53f08da0d72942c067005a3e7a077c27501dd4a0e1678f6302aa47a410991e6a5030b3c7b1927f832a0552146c28d059d316e1278c5aa4fb00b47195275896a14ec93a4c3f89ea30fa93dc02500be030425551398cee19443388c231f1f3ebc631ce7f02911766017850b02e1149627e832509be14942ec85d3089a318a080c62d18b2310401f810122713c961928f24857702c415d80b29997000c31ac4e31995047631a8c4100f60b8408e8f8ea4ef24b493b8938a4f349e449b8a1307d628da93cd27912620fd4506527987da0fa44955277883e24c28c7c003231d49d61cf8f3a8f8f1f1c570817f158911567da86631d4909f622a827d0bc5417e0bd817d0fc9)))) (q (q (q (ReplayFast.packedGroup 6 0x15a42ac4e0d86421b6417580011c1938de19080291b4a3e4c2678e0d876a368a6ccc333098936161bb83ff250e46ec1774d71864a45c2683c2bb01aa39241638e3686ef0ddc939410d9f7e44fc0864cbd8936128c1ae4cb39b7a1312179c2eb05e60edc7064ca79ebe12147584c9386ce162a637c3e5221530f628583df1b320f8a591c4fd1f36341c18649898a123ec42188d9907bd25ae2108d308fe713ac3e3cc7322e9114e3f987c708a606045914931879215e486748d98af2037c50b471781f6236407a46f381be27422c3c06f0b0e18de06f89ca8b0f038403744658a4643da20acc070a6a2dba1cdc0dd14cd0d5606b896a85d311141f0406f85d201bc1cd85031c960d540038f8508ce0f6c8ce406f80de0e6c281853b082a12d42c38e332542001c23283608b0f12d4037839b0a0614ec1e1855919c60f7c21891e2882b10541f0444588ce487220ac46708c21052174c2e9146910567f884c486ab0e6c281853b061632cc21683db0b0e0d72174c39b0a0614ec6b884151bf60ba40038f8506c2119c2308ebf098a10a418342e99b0a4c9c1cd850306163e7c659835505d20bca20ac06f0736140c29d841506c20d74003806308ce11841858cb3088a10c420783c323fd1056037839b0a0614ec20a8cb3060e001c1de8f8508ce44042c3921305cb0b9479d441580de0e6c281853b086210b421484151c66001c7c286ef08cb0efc8ff4415885a3c242c383e087d7037454442e98a061c5c75f84a524e90b968f186110ab20b1c71542e3877e0e12037c2e300de001c77082e9126201bc17482e3000e3b8406b91ab128d0b8e03780071dc20ba4959412981ae4a9208fc25918dd01c64b3892b0f0a26144c5898902fe1962037c0711e6e047c03780db16dd047e1748071129603844d14071a1fe0e6c76282e3250d01be87f82d50a0614ec17292e719263cdc63681dd24960e6c1858cb3088a0ba4942863706ce4a1c1ae846b08ca105409484c50e1a0cac037807107d6203c553890f0176047c379406f839a01bc1f58afa8c6f43fc16a85030a760b946368f370c6e03648eb463785aa140c29d82e509b643fc1cd830b0622324c16e86770ca219cc31b857b21264b9c6368ed7187a296c65e86bb212208c40bb8a6b241e35b495e92b899270e6c281830b05ca14ec87f924b196611141748c930656103c2328def247d324e1cd850306160b541728ed721fe492c1748ca7250e48fa172c53b073643fc65982e50e2e4cac7628503061611146f9840f08ca0d7424884b1201a10da601cef7154d103e262838509360d72172c39b0a060c2c65984450a76103c6018dfb05ca3cec1ae860b1c99300e1cd8503061632cc22282e918063b14649928698070e6c281830b081e4ca483481431966106c18882e90a7644548438c03180a4cb60708ab898070b7433892351806143c5fd4ddb81b6253a287c6c70d5a13b42e78ddb0a1e18142b08ce2a22b140c1cd830b1966111429d8367222a0d72846c0e1150d421e84680db174d0fb6843932d174e0fb45da532d87d64152994c4e9081d44562358465222a1312959c0db2356037c49242e987360ba429d850306c2001c185835d08ca11ac6598445098a4a1c88ad197086d0ba688a82e8a417037c4e1c0e11385482650680dd1509445690f8fc99a1e3f2281bc0dd14713f2651a8d7181ba2a9a687c0df01c2272a485d20b13f9209630685f31a1d114e0bd87c685d3140c1cd84531ae223649938825000e0ba479184651cb1236613a8fc8904b35c4229839b264e32cc171890b24123962411c82510464acc46c4d718736140c0148f6f21fe0c2c6598445077a0c9c1718ec51ae2455421b4d7189620e12229cd7108a50b8e281830b05c64ca2174c5030736392c29d82d505d1114e993839b0a0614ec16a84531c9640dc174c0071dc23c8c17483611ff611ac209919d086e3b5c8aa50378a064c9c229839b0a760c2c81b8dfb05c6445281bc503264e114c1cd8e4b206e32cc185853b26524a1c1ae911508d6465c89353298a060c2c1de9328a6570e6c281853b0e2e37cc88a932989160e12993c00300023e7a229c39b0a7603e407d8453206e04b47d2849306b9341e19684c48e2f0e6c19284df1a0e1c5c6d051af81ba2ab2822c53b1b053da630e91af03bd341e29d839b1a0d060e0c18185059d34a66948e2d864a17ba6ebc0dd14751cf618b84408e3739a48228d468bb709148a98e15045a1cf42ed88ea8e0b13740178f691b5a096c13082cf252a08b414e859e8deb0b8465f8673046230c46eb4175848e08b203ac14b197e193c1f2868b1c5a0f82039c00702e901be03786f500e61c6a037c06f00ea1c12991c4d1264608ba992c4d1051608bc11682b9264741047185321883e1aca8e3c56f0aee2ea2872c56f248d07ee973836d069507ae0f581fb0e8a471c87250a9894e42a291ac0e124694c76141931c8953134426785571f4e12a4308531f843a155a98ec29f03854bee01492de9f170b3c7c592faa63705f498cc575262949fe00981cf24fd4bee0128065018e12aa0cfd2cf033d211606e884498c3318468552f98a9a0552968c0dd107d4b0e26882832585227e2b88575113d340e14182ce8213009c968825b099e4bec730818700264be498c8243047a340c08453199aee33e41164ead803a) (ReplayFast.packedGroup 6 0xdb423e48cb9a0a0e9496988caa4c713a46504deb86da37aa465c4e924c5215646587b51876215225bc17d262907ee6508541051e32141168061046209ac2ca9041048212dc15c81ed059e115c0e1821d039615640a583870c9e1a2c0fd52d3a4c62a9c99289cb04ce09bc72a928581ae252a931ce91154d49863538c230d322aba1d2c6370749475e06f89ce9bc3037c4e2462580be33221d2cab9151229ac5538a9f1a0a0e941298e0f204a4adc27a8a97156e14e42b791f323ee1a9c61186c70c4a342c1c382f71bc1383e8eb8aa69943383c65051d789ba3732707c00b19090e967078a9e861b00b41d2830c9c1f4984553902514f24adc7075025a0e60a3c99291289a0b2ae46828a6b153e40948eb8a5b0aee13d48be822b256e08c4357865118be2aba8ebd02514b62a242bb84f5153e45f4115822f04620a2c95b86a70d5e1a9461186510c4e31043928149029605dc8eb928524c62adc6be8d250f764b4c4685285953e4adc94a9285152d4ade29b8a78a50b13742bb84f5184a4c5418881770ace14a2812ca89256e2a7c52d902522fa29e495e9284a04b2a7c95b8a5b24c64a1455385a3845608bc118823b1db2168c54b9025155d4c0e0be91391a194ade54f92b714b54b4e1889102a56f4adc16b8aa6a56f45f476b8a79256e4af62b78ab6a56f14dc27a86a70d5e308c3288627045608bc118827f1afa30b439288d123ae4a9661d87baa30308ac11782312301497e06b89ca9a0b497c54f8d0514be29bc559817d09e245f4115822f14fa08c413f89cf0a6e317c73b86490c96217c6118c3101ae35f44a78e7d11a9341692f8a5b14d613d41158231155e34144e552858a6e49ce27a86a5155e31640cec19d0455497e55c9261153e498c29b8e0f94d62adc92f84f50a7215bc96386ab0d4e272c46886cb18460e9c0168e0ea4c745f453c526185a63b5a8acc0d722b1497e53582591395492e0bd8d12a2b349344a550d18792377c9595079994608527bbc6af0d4a39bc328869d07ca41e40a44e7d802e3132356d2611c8117c6278817b0d5e344c32882531cfa40ca295c4fb05a21744677852b22b209b47bb45d59f0213ec2f885d10ba90aae0a486490c9a316433d86ad0d8e1ac41554e118822091c07c4ddf803e348412384111bbd17562ea8250833b08c462f407f802606747b7807f1c224344055822291d70044123924d02ea03e408288eaa47f05ec35386a5184631640b38e7f0e4933b62708ceca0c313941228e15045a17a42cc4157831209141d7911d02ae08b400c8cf91c2d19be3379060a43b007492f459187c60f7c2c8849f260534de18b8d36a2df14d498a4f2180260eba6afd3071abe34d2378d16f0de23c822fac3e1238217d4732c48908e5040e0818e64a427373489bd19f260117c62e385f10a7a33ea2dac6ab262a1b2c0bb90e10b6943c61238011226d3836218842d0852138c20286d11c1a13127dcce29059d3abe8788d1e9a2b3ee468a8eae8aff15fc28a43a5874a0c2a2b5c3290ad614b28ffc4191ca5478627184050d2e36ec2cf849b2372121c239445d848a139470a859908ba153414e822c9ec313747b04d1b85a6346a719c3fb233936662318dee865700a42628393065638ca19ac3351b313b9e20d8dba927b36dc52b473581ae24f2226c5010c123b8c22684948b5724f406b89bc8b47168420d8ee70b4516963418c730cf21a74264817f1a3e169428a45a38b5a16ac2d187349fab3ebc18b8fd4a3bf113c22580548107124c041812ca3a70b3c0c68266a37f316497e50f789364ada843c49b23bd37ee27b89969bbf474c07c43a588520e92638c4f718e23eba551c8d5071a2a8a2f2c8b313f20e344fd458f8a3a163a2e5c32b098917160708a3a8217112408544958b8a17942e5438fa1ee377a154c2a909290c86190838f1bf6418c84350ffa1fe0e7403383db06bd46ee14e82ad05214676909846707c145d615a855a9dbb018c76e435d8a760d7486cc39121b1190e14e86429d2b007c74a840719fe0bb2843c4d105dd1c5e00f84071d2a0bb4193801f210e101c21682ed06420c041819267098a122438b513f8eea05fc4864e4da10e3932831c00100060d8426a830a9ebf3d7c1ce90ff09aa3c1a6dec4611b7932f61ff8445098a32f41f14ceb87f2418a1b1c53b06c20d8c1c8844486470c8c67580291f26133c7b3508787f20c8c17582ed00024042726ce4d1bf6421c22283991965393617483df1c9a0c8488083e29c9b134426a8e4d061943fe87f8f5e9e97122c8df460181aa178c16482771e95035692b86010b2d021e10f83c1010e012406a5115816a0ac61588132a2030fe422250ff89aa34fa300c2a30c01346600a8d18a1ef00046c64d49802a3522867c44324c50ba6214842d06ee0ba484384d1219d0ba6214838f24ca0ba2867c42d08520ddc84384d5219e0c847268da2a19f10b4214837724ca11148f050879bf611141ae4ffb9122073457d4ff186523e7e0338445098a3b041af4f9b8032336277ccef91d353e162628ffb24253c1e033802d05761c341854ef9a59e0a0c1448ef91e0d3cde0fa82ce9d7f0054012833301920152726c00105dd1b4627190c1090e1a5a13cc429085a0c9c1bf84c525a6033c20382790da10dfe00d83ff06fd105e25e84c1082e3832724c2cf03da)) (q (ReplayFast.packedGroup 6 0x296c0e08a9f041608a412a8257052613d49878c73187e15dc29986a70d8e49c434e865503ca27244e689c50a22173c625841f0ac216c41c386050ab50a4e0be8d6884af2afc54e8ab5083e095a12aca5b04162a7c0e085b3074a0f2423a822909ea09541498dcf261e194418d8f7e852708a427a801f05264c3c22c865105820c6e19380290e550b060d387bd0f72173c0be81490e5a08c433342938f822afc55a8e730836095e7fc89d084ab296c1058a9f038216cc1d282290066069c0bd83c908ea15dc27a8a9f0de614cc98784592496194412985a7029108a611d82291966095422c824b0dde005427a85770d561a3c2718257083e3bec6bf83d884af13d425b8a948497138c00f84111bbe3484123840d0496178a12ac4f50aee370a114c23b09c6466c6ef8cb30ddd082e1d2857714b613d42d981c1153e38dc64f820b0de614cc22c86ab0d1e09543da822901b6007c3be425599263352114c577083e3bec6c883d88417327c2bb84f502f61bcc299930f0d56492c32a86510d1e095412b8d9f02920a4c10582310452036c22c85330aee253439d8739128a0b04625841f184a0e241c583d906360f9c315422984a615dc29986ab0d1e1164114827f0bd616bc1ec83e50b160d9c3884c9f993e444c896c0df0f25444e2bb84f50de614cc91f4e3783820e9452d84f50b662a7c11d83371966373c06d858b0efa0d9c66a4dcf81b62542659c4f50aee48fa19bc1a9066e377a377c0db0ef91a6638b8407233639cc0148e37202210b43778cb2874b296c0e085b3074a373c27a8a9f2226341427a8a9f04761a9c357923f1846194434c85b51efe3a8c743817d21c33c0c4a28e8915313a1e00a86af0ca20b4454a894915623a1c8fd88ce9d0f30ec61c88591d0e29da751c2591d453dfe3dc87bd20d61df22dac4070b6a320234ccd0509ea2a7c11d86af0ca21a9c6118e0d1d46096434c80d712913a8e4e489cd20d62492706c717080e320476083df085a11ca6e7c1c10b66296c1d284e309ea0b4426d85311c3a42dc25b8aa49ae305dc8704ccd880a45c46dd82eb093644b21d2ca9f074a33346b88aa70aea14cc26f84f505a2469498786a7099a48fc328867b0d162a5c3dd80150da645ec55b894b11a232bc61d91a89ae333341d28aa70aea2a7c29984df09ea101434b8dbb1b36126c20d84731d820bac188923f1df61ed2666c3a5193e15d454f853309ea383224ec32509be446c2028d711b42127417543a589be2ab48d283a48a4b3dfc66685251b9d38762028dbb0d2e1b4470e45b38b662ae26c5d0ed04a646022d9cd8b14b6070454f93311b6215dc27a85b3256e2abc353817d266d16ce27a854122fa0a3c129822d046238c43028aaf02fa2adc2e785b31d461b128cdc015005239cc193919b06154cc66c58a5b153e4cc455392bd26714b4e969917ca5eb4bd48c05339a04a2abc0be84f5256e1a9c99bcc23187e272a99ac31d1cd14cce12c90eca66336c40e0532f87c20f7c2f690c0a4c3475c5554d8b9b160702706d23f0f7523ae4a680d713990b6e7068dba81470cd405141c19512070455c41fb89ee48fa0e0c1c11a3a07ec0e088eb153e2aec1e490b7152e13d429986ab0d1e116420f8c2507b20b6c2c54f57855a0a44164826691d749840fd81c1079242dc54f86f30a6613d406d927118824cc43dd80290e560c446928e6f07ca252c4758ab68e574cbc18545a7846208a413f85eb0b4e16bc3968f570e55370e3538c231b854cc627a923ea65f0e1c8e2527384a64932930cdb70383070455c4a7f81ae253a0e0c1c114d50cbe3d788c705ae30ec6f58850838329fc0e08aa703f62a7c52d832f04a608ec27a92a524c121560be8858865f07ec54f823b03f60b5c42a8a5b065e13d4353867b05ae2a7c6f59273152e4c9e42d89cb1876109435988d0a4e7094c92587baa07f0f94738c3e10b6b4a6c1ef432f84a613d49258a9f1bd61eec782841b065e13d442d8061207e16d20e0c1fb038239c2889caa5155a05f49878c73264d39c654f8a5b254a08ec9394d1b80c2346a6b0c7b91e061ed20e0ca7f03f62a9c54f8d61047607026b0c2d710ab341429e8da88383296c0e08a9f09ea1abc32886a70cf608ac118872510aa2a5c6b089ca90ab13d46f586a70d8e308c33d82d710aa4cbc21282591a463ed46c985b7070e0c440f286050b6a13442af4cd38396070a0e0ca9f038239c411dc5331575070616b84f50aea34144e8822b045e3dac26e8da9249a08ec12c8231051207048a78cbb222605dc3e0832f19a63e2c294822300b539c627a86af0ca22a7c11582311bd61c944e5885b0f76035c0308e711295346e0078d1aa65f22c441c8c3b0f254cae118913aa65315d46895327987e271a6e1c9d11b862ad2931c36d1a1929fe54f81fb14fe29ac55388cb14b629e493192a58aea2aea931c2d709ea094c96386a71846272c4688deb187e216c0bd92a494ff29fc5354d058ade15d455f4a7f953e296c53f8aa709ea232c16b822f14f209fc8b48abb11a215d491f8deb0f7630ec42d4a7f845e09fc27a88cb14f22aec2ba8c2b02c24c52465c5330a6e29fa1d2c9d101ae25420fdca891572232c1d28d05153e296c9938a5b03f6498a969c25325a54c9e54f8d1d04a635a40be84f50aee2a8429b8d12a5a7186c1188fe288fb) (ReplayFast.packedGroup 6 0xa3c7f1917d1946160483c80070b2a07a42b54705824e0b5c38284e91905324e2b78a8a8e0b2a7c0d487051d224b5412a4c4f9b3241e41c98fec8e0b00bc9378253187a106c396870504aa2ab6123840925ad1cb695b8aaf1a8e2ada382c2d709b64cbc20482548de707e40b886138c26070a19bc4f309da2a52093caa71512049c19b8ab9153e2aec2ba823b05ae39c41f28a9709e63a946f58e6f0cc64c9c70f4127954e06a435f8df9005e30f49378dad19d2096c130820d059e049c12a46ef81ae250235fc02f1be63d848038c3d25d61c1203ac36d039a353c0dc86bf00e90ee667e918b090e3d9219bcaa71572383c1dc8a8903522a7c37790730a82450c94c828f22fa328c19b800703f215ae954856a8ddf4af455b92b705ae2a5c27991f31bd6198c4e59327084a163680a87ba877306a41dc8aa68ad74b1480043b9a00e00bc651926f04b637cc6d68dc723d20b3a10ad1d3059e15ac262418da00e13746518c3d1bc636642168ee9098a0ee47ad818d04290ca6262832906190f9e1f383de8ac30c5c29b82938e9a34b40e0c67d07ca1a246fa41a994d600e637982930b1a00e20b1c2d109c6322a01cc2930de6058c0e08a9f007206a411d87110d4e1a946118c59155e36dc0be9312835306a455792d31b6d06a616892b71ad2296c0be85611a26094c95d403982c600e40e08293079236c42d892b3002a0b4489e81a91e7e38448e886bc8b630f24959841189c61044123817523b645042cf403983820a4c3798163153e00e46db8aaf0dde1cb411d87110d4e1a946118c59155a1f046b08f7f08b2094c89e822f0b623c6a556c7110be11cb637787bb25a64adc39646ef9bbe1bbc6d882d109c6377c26d85310be215e46e74039953e296c55780390476434438885f1225900e616890d107922a7c5568531256e00e426d4aad8f761cb62b0923e85271bcc0b181c1052613c42d38aa505b61cb2427c01f080e32041ef91c1085e399239dd11b1996352232ac4bb096611cc92e458385b610c47d883df07f23094729451188621132149c6f302c6070452d85110e762a9c37981c102c60b4454f85830476213c00a8aad02fa195461c8a9f15762a5c55b88d10ae20e343538d130cf6094c14982fe989715c4469465582fa2aec55b8a790ae234cc984865510b5309624f8494955b2a7c55a8ab1152a15c43538e870cf6101c64083df083610bc17e847306223b047c9484f953e160c379823b109e2aec55b87bb0ae217c2427cab515621ee4311c571247d160e0e086f302c60b4454f86230b05113622683de8c47450c5578a9702fa437c29c860925a6115c2fc92b714f209fc42788d118764b9c8d48622909f0e348bb83508b07058c0e091430de60b4454f81a7155e2a5c55b87bb02fa0c747e092d3230e4adc2e685831dc61ca48b690688e770b4427184db0e762a9a347c68f128d1cee2718635231a1a5c6dd8015199a10bc2158739868612f423945118382058c37985110e5a2a9a28dc28f0a351cb62188fb107be0fe424a849f089a394a288c4e305b6466c4e38ddf0a211cae6dc86b28de718dc37947118af215cc55f46f382c62a9c26f91a504a91b1e4e8857113991a3e06b89c68bab137c8d2822b045e3dac2ea45b184fe18142f541638c6e058a17bc459099a19d43488d2518a20bdc73a416382c62a22149c41b0b21058e5538163052607042d88a5a8ccf185c3dc45b1955e05f455d8a9f047616bc2d88a97139615c418b8ab722720b7c1f283df0836438c129915882c7058c553443580c2126481c903b059d058e14981c102c6296c21a866705ae143455d857121263232333ca9f047616c616b8a9709ee133491f8deb0cc61a2c3dd885b187623441c68dd10d6510d621882d707c60f7c76d8e531c9612d421a8c8c82c7296c0b185b082c305840a445b1953e2a5c11d84f70cce2aec4e58571156e16c494240eb863203aa333c2d7247e1a9c3548deb184630c453c87bb10b635f432acc3b11a1058e2188f0514f21eec6a0817b11a2079c1f1859107be3b6c7298253244e4a84865816306224c32315cc5918bd185e61d88ce8bc72a742b88a988b672ab42b88aa88b6305d4123924d189e098c8a045af88620f8c1ef8edb1ca6489c9508e4b096a00a41a245618ae615822d3c4f709e22a522c6c4f11ad10a4e31b82928ac3037c4e6429385262a9a288c0d7128d0a4e14985111d22158427492d5247915861498a5b0a2215822c0cfe3208245f22b0caaf24a62a5a288c1c105263a4421883df09d20f9e2c68ee2874b019403088c508fa213a149c293154d00e68be828f190a001c01c4293852614340e08a5b07ce3a442688a89074a2a5c84984d105ae2a7c95b8a792286403430484570bf209fc30b92e7081a1eec61d88d1071a079c63a440d89ee05ec18c923f1f1e47dc33b864f1ffa16040a443e783823a447d8846325be00b40039299086218246438ee32156174c1c943a58c120cde8a18cce85270a4c553431b994245f2149c4dd1d21095692f894a83830704535420b9a3a299a0e0ca9f0b66082c560853314be070412a8abd0ae20a4c55984f102fa1abc3288e89129e4984160ce0d0b690a4e93084df234a095e4a780d7139d09561148aab04aa092c6ed4255866e376a114c4e3199a387434b8dbb064a4a6a105c5b3074a))) (q (q (ReplayFast.packedGroup 6 0x3f4c33183e5242e0f7c20d8d7b0a0a0cba03ec537062e0f2427584d702fa158498a838b071a08ec041807d187607dc0e6836d0d75020e29b831709d60da455e857f0106273a1b4c17d062e39a48ee85a50e9e1d443248671083a1c9468682df06d203a41b58694838313ac53e8a7b0382173c2d5831702fa4c5428a8fd70d690d362758a77069a14dc6f588590b1213ac35784d7247e1fcc33345a394b610dc177805109d62a7c5578a790a6e168c2d8c50514d5168e18b82f502fa4c5489c8ab90b460b7c12983e51ba6438a2d5c50514c116262828a68893b14dc0e6836d0de910de54b84118a0601421a6cab30ade2ac219bc50114bd0c8e2828a5085df13e40284279a31633f40ba829d1e9d095e1c68d11069a0794669814a847723542b788d283ef21742b7885e838329f42b78a7a8353324c54641278632070203ec7bf0ade1ef2028c1a900a209cc03e40fd835a05ba028c43704f203f403e812703522a7c191805103ee2a6c56089cf15562acc46a853308b213bc4b541f7a16e104411d825680a300ac7d48c351a5e07dc0328261213212ac836804900a2030406482ef1c361b62191c27901fa049c70e84170352049c03e82d10646009c9378261004e07e429e900125964b0c26d43238352049c168807d04f2127407e84370b6a16ac1918a9b139e2acc551894f1cce1efa191c279024e03f470e8a9f086e16d40d482d100fa12742d588eb04760cdc35786510b12001c8c181cb195e0c8c4924589a4de09840fc853d20da136c254cf0f095112760158d2f1942129c899443784f206a403e80fd193d108e6a38ab4882f341455e82af8ae22b0212bc4f30d4e19ec12b838d055e1aca208cde115250abe691841f138d09e6093917b00f909de2f08df704ee08aa07ec07d01fa06a212bcfc5119907a6331868b0da503f68be8c85000e1504147917d04c21bcc116407d8c6e01f2041c6310cc60c740c080fd1af501f60f4807d024e06a40418aa683d307a403e408384ca1754157407d810601f412b83c9216e475c54f88cb024e06a46db8aa11bc213cc26686af0cc6194499080df116200ac62e88392312354a12bc07d0106049c12b8aab1ce2273c2038a7e84af01f454f80831196049c0d482571a0a09e42088a75152613cc26686af0cc6194427989c7084a1acc466802b18ba354c8c48856882339c42038254864725144a888a709e6109436b8ea484f301f4041812714ae39c44de84070e69095e03e8083024e10443478173880a39c203ec083024e01f49308e0d04ad01f613c83c9256606a4093827907920c8c20b8a9f010600bc6db88cb19e605cc1298423064e39cc03e9156884735a421b87bd08461e4a21bc1810e362ada20bc02f1b4e137c1928f171e4a368420b801b094610dc25d8f671b2d0c8e04181270b6209e654f80831196049c0d48323093a1edc2c48e7302e6106c12982791552351c55245898e5a1dc4326870509da162455247b7864600bc26f85251b421eb62a385628ee33834553432386461044347472da16e0c8c68247058d5e19442c487b7128e2a940c08e888b1300bc61e926f0836094c2c480d70be919365548e0d11d512760938a571c1a16aa191c49d05b501f625d84c1064601f41c145ed89da3a3a041c637024e06a454f80830c9a17b455346b184ae15bc47545ed8bda362455c92b709e62abc55b85cf23e6198c52d89cb084a1cb4359930704a63c9c93780270ee117b62718ce7080a36ec34b84690bda10ec22385968c9b2a5c041c1a9024e2a9c54f92b7010509e6017926f187a491416880150d320c9c0068fbf1dd2015402c821f015609e47db46179aea49947034083805e30f4937841b04a6375416d858901ae17d400f8407041e33cc7778699010647022fac94f1292351c4a64589939e27246a389cc8a3b00ac0f78daa88cb00bc2f790c308ca354a093c637024e2a9a157c265253e07841178027055e0a42093ca890c2e049c28e8588838334b40e082fa8b1306a4132929f03c208bc01382af04e60a42157c2c5058e0abc0d6902a8a3b049c28e82730351147630b81a9024e262428e84c90e0a2a5c54f82651ffe4a7c0f08591045e402c118802b08360a44157902b02ee0524324867b0d66389417e451d83521eb446281a905ae09947ff929f03c21644117900b0462000467d842f0522171c16282af0b9a1744815825102ee14740a484db0c9e19342fa86750d620f947fe85890f7923164c48a968f5b06a44c4870594aa06a416b8a9f04ca3ffc94f81e10b2208bc8058001005633ec20d842f05221eb446285c7058a0abc18c838d0ba240ac128851d09b63e641f285f48c2f07a409343b98056422a0f4c13d0351049e5538ab9151207a409383b9153e08ec73883e50c2e1c142ba8fd3152d0ee609381e90771327e0178c9f0a7a400482481f91d2611941878556877306a40178c3d193e0ee2650cef103ee01947d4821f21ea00321dcca9f035230f4017926f04a6106c39689cb01ae252c55683b8993f14f48794617956a14cc30b470593a22a74212926c8c2f0cdc16b89c9152a2ad42128cc10aea3a946bc8deb0cc6216435986168b2b098412d802f03f240049618efe83d307a455c458190be30ec46a457f8302193c35a857f206515ae2318ddc83d3049c0d4870520e613a483985412532) (ReplayFast.packedGroup 6 0x37c35d89ca8daf48544e046d38b6208c492146bb879211aa34fc319088111ae05d80e113b9102e32d86651af90e96327865b074902ee07080bb01ba487c51a43659fba145205dc0bb06ca038420580d90d3d102e35d806702be0b5400f8eef073216247ac83a10a5e0dcc2358fa5081603d407d8275021e1b64412906e8d3f49a44d1436581760d940709269174e1a7c9348067101e13dc29f817b06321104367c64f0cb61b0e84f87248d3f49a403382d501b20e644d140bba42a02ea31bc46d0d2d02ee31b80bb01c222d406c890f240622b205dd2e70d861a7c05d855d01c2036406e8a3308da320449946c381761a7c31b92d10aba037450740bb8d86038406c80dd13fa11b46408928807b02ec18e803c8d8718dc06e89f68d7714fc6c146b186e6122c358469f8c6e14fc34f8d8311e51ace86f92128d3f038429f869f1b0618dc06e883f06ca13dc29f82d5039a3b5c5d3846d0afd1ac623686971e261a54867469f8c6e14fc06e8d8313ed1a562528f868c5f0c6422092da807f00fc31786490e491a3e7898ec508360f947f2464d89ee41f231bd21506ca038431b864d0d1e11b427b853f07c60f8406c80dd08360f946618933108e22ec67e81cd0afd187e27b8d1105fe094c33c861f04551a3e06e88b914663fec8b2464d8c6e03841b2864d246d1a0620d83e5198519367898ec501ba106c1f28cc313fd18de070863705aa14fc677864d0ccf037451a464d88da437a31bc36505ea0b54111846d1e263b142218dcd1dae44da111c0dd01c228d202bc057044614b21b2c0e106c918b62b98b848bab005c66c447d89ea47e21b2c47d0a060d921ccc02519e10d962ea85a2860b11b4316853f06ca3e5c182839920ed18b6214907a8bab11f4281847d08da0f8c1f084430a7e3b94001921f0baa366431a850106ba10ec25a83848bab140423685b587c60f84221843b0962182c7c345b182f631ea23ec47d0b0e168e06e8a1a88fb0b5429f847d1b52161c93488ff240a168c2d5c0dd13f1168e90f9205239611b429f85a321be2f622d1c4f50aff079c8a185fb04fe06d4330865f184631647408d8e88fb161c23e857f179516267ac83a122a9160661f8a1a8aff481490f92690afe481490f926925ce1604481855d16b916062368ec50a7e0b548068593228515fe973857f02fa238c8488649184630fc45b457f8aba2d622b0c2e707fe0d722aec1cd22c911f62c38bc921763b1495f80d9132510de0be831d1a6a39fc67b441180ca07fc79843378a062a72125c07d05de01441058411154e15dc19b824b05471404151424b81b614042b9857715662af44a7817d04964934546825321c60f2c7ea4411864615dc0fbc50103ed0da63458ff4869b140c54043238a062a4a12bc50514cd08ee03284328417082c12b807d05de014454f823b051e45f41298c8500ca16242828a6714ca231c280838d14de107c34080db0b9e24fc0ba8a6c8477095c0288a9f047614dc2d5423b86462a7c02882ef00fa095c105858909d61aa435386a5186219ec62c85ab0d72140427584d70a0a29bc5338a6510a24c8411d88c718761eba191c05104ae0c8a105c25700a2142c03e820a84af01f41778051153e0da41a692d3069a4adc12b43a598c63c0a1b4c07d12790d366b48aa4855725342b8895080fb01f4280805085471414537407d80fa16c4028407d94b6070403e82ef00a213ac2678a9f08220a8c8d28e1d082e05f41558ac1129e2af4299855d1d110aae0be82ab261e19446398ea321c10aae3a98755153a25441558abe854701f41a682a3151e15d454642a38822070452d817d00fa0a8c54d8317227240fc16f42a38822070452d817d00fa15d41518a9c869b10440e08a5b02fa01f40288a9f04ae14cc5608a9d151e0a8e18b8ea913a1095e0be84eb262907061778aae80fb014454f807d010608cc0e085050546298a0e0c50503820a3c94c8fa100c2231c23e88508467020c54f805105de01f47f1823122fa094c119817d09d632ea041c2ef153e014403e8257150e133c04142a3899e469426a92991fc6332c7c4931d0546153c7ba42578b12140c54a823309aa0a3c94c917d1fc63e8403082530462233c42c838d06da095c20d83df07c60f9422b905d05c108ce1198a58865f0db46f3911084671354267828f25323f8c2818a55074a294c8d28ccb1f124c74151916283ef140c54d41c18a0a140c53241a9870e42f4737407d80a2140421b8a5b05de01442678a9f00fa07040fb8233035246943584233865e14dc275823b0d4a1334354869f0cc61a2c6188a89046607343674233899e469427584d70466005488586d307ca16041a68c3b105242cc42e434d914e42cc4694233899e469427587bd0f7e1df43b28233003631bc747432f899e1d243a38a7d14e229ec8d289410b560aae119817d0d8638fc15541f7899e07040fb834d06d20cbc2678561080a36ec20d8d5e8ac3141453143698a6e13ac6c581cd1512446c97288d118ba216a1a6c4cf09d607040fb8537096e08ec197c50514c61cec3d7423b8a6e133433186a50d3a18b40c0831d007a34cc90b904283ef133c53884050c6a36ec00a841b1abe1ec20e0ca87010746944a480d7139101f621b8a5b05de014454f85a3069a070429b807d01061414537856f14d9020e18b84eb099a)) (q (ReplayFast.packedGroup 6 0x586129822f045609fc118816118551bbe037824b08d6199a288c0570dde1bd401684fd245210a4216851100de092c3848df3098a15ac3474709805a13f435d817b0a7237cc1d385ef1b9a381c188851707ca156416f8cb903ca19c41188c23220a08aa382c4fd1b32378c18646f58dde13f402b802d1a820e9c2f78c990a2e359c7be91268ddf01bc301824a8b4713d4377451180ae4314288806f1bfa092a288c05722fe015c862806f04961b5c235805701ba168c4fc82d71876210424ec49d1be2144236bc06f0b72092a358cd4123ea289a2e1c2d118d5031e06380528b77037451745118a6e4444342868d18b2189c35c446b80de038412543b182fa13c46894339979649ac4ca432b81be2902153c5390c120a9c08c422381b62652107c0df1401015e03780570495069e2e79306834b106c71e8ffc82cb10947fc413981b20374452413199fa47645568175048e46e208ac56f1205015e02b901e814f0ec495040a1880e083c1be8e0680af015c111806f02220ce4050846b02f613dc08a813901ba0e34053813113fd04e627b831d065504c61c6817b09ee045493589f702f60692050c06f0446015c088833908d605ec27b80dd02be04c428881a7022a028420383df083610dc5f440a182f60bd419f813903ce323c32d866314160c64833871d014232c209cc17b168a2d8c18c813902ca1c740528e8c8a2305ec27b811524d605ec27b8b65191e196c5ce831923ed11ae2358805071a029c06e879925a61e8a235c6d7071a029c06e82d702be3bbc76b86b10f310ce606e811100ae088c03785c3067228ac2dd815f0a0632645568511204a1bd4278846b14011bd64ff8a4109ea11aa2ddc0dd0b8628ac50e92d30b751bbe2b7923e822b3f8c08a917c88d714dc23543398b86037436b87a325a60ce43cc46d781ba1e7a2e1c0dd0d7605ec2dc8a1f1b9a13e416b8ed702be3bbc99286d703ce14dc37782530b86459a377c22b045e08c413f814918ca06ea36bc15f06962802369c53703751aee06e87a48d670e4c95045c384fe0464894434ba532409497b9072834b4bfc833411181ba03be06c89348177036449740a98a72182428092b123cd015e2e1822325320184054856b1dde04b47f1917d04d6094c118800700060a3c098854100ae13dc17a815f0c361acc1c680dd017604440f681c30d7606944238f6d069603bc50783e10e123a5235dcfe3048e3bbc358c28f0d611ace2e1917d04a6088c7f182310c3602a403786b301ba28a2359ceef1fc6091c147815f0d6313e408c902486970db4624834b08361a141ef8c411bc91a3e06c80dd125502a602b82230b863f8c8be826b04a608c494c8061000e000c147854109ee32ec0bb914f01523db40e1411182221c5408987208b87015c2e1838d014e187e06e8a008b8701bc2dc432b98ce0e9202bc5c300ae1504111815f051e187c89491e508c60caa30fc2d725f6457a02bc5c300ae3f8c8be823104a6186c2fcc0dd1439170e02b85c301b201bc11185f901ba187c2b5832b80520caa30fc929067224ca2fcc0d900520374497856b065732648088fdf085a0caa2e1c06f00ae0f7406e85bb93f2287419cc5370949015e06c8056833f1824991822c80af088c0af861f0bf2187c1118995002215040af92991fc60a3c8be90f11dde001c0308e31057244a40cf85bb0b864bcc02b83390e4d187e03782230b72180c7b78f05070e10a430f856b0725187e05380dd1251180e06e8a1e8bf33c1427e843120490da606c83688b730374515457f81ba27ea1eec0dd14310da606e892e82370da41ee41198c1214e47d981178bf2121c30140a783ce046c31d80a7022e046463a411b8a6e1984343811b18f90e960be83a48223045c088871889f713ec7bc455d89be0baa252c1e70949046e08d8ff4894b05f427892431d1a08c463c446b83ce1b4a1eec53708150d762bb857312450afe0f681c2855313a464c411584a608c465d40bb88ae046c08c81150bfa17ec15f82a90e2501be03780bb14b501be1ee806f08da0d72037c06f017611ac4ab83dd08da02ec1f183e108360f9466180dd13bd11ae1ee806f05ea0b5476b8dcd08da0f8c1f0844308d501be03780bb13b111ae98090df233d0f7605d86bb08d6295a05dc3dd24d202ea1eec3dd243e02ee05d86bb154d01be35d806e87bb1aec05d84a50b7214fc30f846d07ba23241aec3e307c20ffc358844306b90f76236853f068e079c1ee885307c60f8477086b108360ba4221800315224a1c65e83871e1a21548cc43dd88da07342ae83dd09ee0f8c1f084430afe0ffc358835c8aff11b429f82d50afe2a1a1eec46d0e0a480c9178e4d05d21ac41ee461f90ae2334542855d1b062a922dcc4a501761aec38d86d708da48541f08a71080e1bba252c0bb0d7612942dc82f5154e11b430f88b107c60f8420d83e50886330c06b88cf114e33f4359461fa5ce073423683e107ca0f8c20d81e709ee187c1c3928706ce32fc17082310ce208ac61182531b1d16e60378a96894b1bd405d86bb0e361b5c902846d05ea14fc1f183e11dca035c8f2868f08360f942218003000e25043d88cc31dde33f46ee8a77033e3e1c25285b9098a0ce402b46f581761aec38d92050de915fe76b857e8e37485453a47058b0e2a0237ac58714e51bce3e386ae8d77) (ReplayFast.packedGroup 6 0x15d44624619868e1862481c5312126136a475c4f509e22902471c5331839234e2998a48814f3ec421883df0906029a467c4bb096610a4591461981ba0bba1c7c5250c320e3c2b28830871f14942b2838e918f037403e478f81ae1e3a42ec0d9124d215e06b89b28b37035c4c6459581b224ea1c9c29905210c3e7a68757059d0a7606b89ba8383293c2b88a4a831b22d461e8429005e142c937818d0382313c2858989005e49bc61e84291cb6096c130830f07260b2c1208e19045a0a742cc859b09a2100442b4393931200bc8a282cf1dfe165c7f684010725070645a802f0a1649bc12d8261031a0b4c0e08c8310ba13a428ccd651f71070616988b5005e142c93789890b2a0d1c69d825b04c2094c61e841b03823594167823d1da635dc75688c70a31232e06c89388beb035c06e85f4918f233c4634519831a146455741c1868e34ec45a81c1119601f2468c2cf03e24b2a465c02f0a1649bc1298c3d0836262406e88ca919f035c46548cd8aea2932465ca471a8e2912464c5751371231e4d98d47136123162b88c18917727b406e8a68860f140c1ef830707fa0e4a45bc5070b05158e2b189f28b5f10248ec84290b5d22d62918a6a8f2f1e5c06b87808b5f2ab4926824721a50c1e1ef8d39060d06a60d48c508b07160c2d748b1959e15d456648a7830242b2452cb290aea2c9a439c4ed1bd521be21e826690bf14dc2998b2090bb3a446ba8fdf1062381a42dc5370fd9174e2998b40832346844f7418d831a06442e987b181ae27ba2e9c4e1243a25ba0c8c4e109fa0b4c0c49007005e1ec40b88f53245a055c8ae84db0322149c88b823d2231151627e911d0bb610041fd92291be646c2196c2d319da48b421884e1243a0ebc91285d3065a15148c947af86da36d210ac36d0f5d01fe1698029002601fc006418d8a1a070442d8c3d085a26240179007068e13f4286885d031a09dc9378ca30106096c06c89351dde15ac10a485d868e0374028485b89fa148c1a3805090af0e4c2aa445d8312117242ac53d1c91214e1fc8d8490a313dc69646bf8c121afa2b0c3f90ac109e655682789087138c666484184da474a06ac4cf01a91b4620286d08e230a0c70045dda3ca49f2109c2132131121e2588486832306442ee45b38e2216ca292c4fd0a490bce1b982f290630fe4932454589f21512249cca32571022e249808a904b24c485c44658a16119223ec4f708f901ce28480728fe7168487247e585ae00323dfc2d718d91ede1db8ef48f6313fc75047af8a6643223d6caad23151e66152912286430dcc19047938286015a1e3c4c1078d1afe28090aa865310a4194404b8a7a012a1d1c6bf13e90e3e6c68c7f071e00041d18f4b0c311656285853d0b2a136a3c3c0dd13c91dc606e89f48d7f035c4b9456381ae25c22a4c0d713010c2e4b680d713d907061a3830b0382148e06e89ee86170d1c0e0830b0a33037451e4487890e3c041f0430b805e26240b5c50b24de0c3c61e84290d7e09dc0b583010616152c6ff430b8602142c2ec830b0a321eb2185cd870aad05ae017850b061605ac28b85230ac615240b8416b805e142c7968ce302d6134429347659a9a073497347558ade2c3a3a4ca410e6b035c4d6470181ba274a0c8c5e11bee064490740ab9b0e15648f18554810b477c05583088097140c1698ce1074e17bc03281ff005a3e9c05981c50786012c0428fa2874b015c57d4395872a368a02bc3a500ad1ac643a8c3b0fcd11ae4378c3b0fb910364188c3b0f110d0e6e28342874b01bc193c0dd0495015e23582d7064e103402b806f049628f438080d90d620e9429b87350e92101c1ef841b086e1e9461d88488e931cd40be82d7104e30ec62e877b223610dc18e8937083639a422689388e6b494c16b883f125630ec098879b142610dc2d1841b089a28521d2c2d7108624bc61d879f086e0e9420d867507be0f942038ffd14151ac60be850f0c2f14dc515446b88d628d2287c1cd09ee4bd439643278a1e1ac42068057143e00b438087490e6a1d5419385ef1a820e9c6e2842d0c2e20fc5f3805f05750c9e9498327107d1d5639a8057081a00b416c92e700be4a4c2f78d41074e1d4e6e28be7085a0aea39ac4f102fa015c39a87008e9314dc01685ef1a8232646e284310c2e2904507849d112a424c94985a30f451c068bf8a008d63015c358802d081a0e9c3808c988d6311ac50d450f80ae01bc3a4917f13f6092c287805700de036450c86b1039a4b9c73e892e8d633dec87681e504a608bc49790a90bde35041d3856b016a10b4386450f88d6015c0378bbf0d62015c6a0841b0bde0c441d3853908d601bc06c899b1cfa222c84881cd0c9243b42878253249a2f8a3a8cebf09891d3e4398c3b0fc91d26206806f14511d1e278872c8e6b14dc0e68d8b1a651cb635486a51862316435c4721899e3692193c3270bdd1c7627a84f117d90ca627e842d06511c6e06f879a8e331e1c06b87a08e2b037c49a43d58d4e314433d83d505fd0f5e1e883d718891c4e06d91ac8e13308c62c8f328ddf0364494440d9b12103436bc06f0496037450845118cca193c96e440d80ae45fc037824b0dae1bbc288850d00ae03743848a010a6e3734849840d0f491c2606e82d71876280424e92e68deb1b3c0d2c6630cea069494b46cf82f61b3a2b3c56703c5))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0a193c20b00ea0c9c2a485cb10be1d4c01c485f8a6a2cc23eac5cb03211d4e1d385ef1a820c446e28345078a0f0c21684bd128a18ce239827f21520f8405a83e503ca397c16f4549864e082c03a8039005a0b4c38785cb114a114c6df8d3310d218947234327864e172c4f74525908e351c425430d807200b43a9420b8072082c87c8ac28417161c01c820b21f22792105c327041615d42b78548841700e410590f9162d082e01c807504160c9c2928e7d0faa43e458d84ed06191496292803912921f5487c8b1b12ca13b445386330d5d1f5687c885e8a4b00e487c87d4841700e487c8b1280eb00e48628074814f218c56b89d5041615d40538adc84172b54439852501ba082a2a4cb870b5e152241dcb7513f51bfe50b8bb31102096437f470f8b0e1c3a358c4f516922d444fb8ad102fa15d412c8d13060e161c5a245118f2608ce46389d680eb1444358883b046625ec03a898116022c2c2ba88730b0e2bd203ac1cd130213d403a8575182625d452449818b0e435203ac039005a01d4699817d0b0e2fa24bdc86515b125d60be916090cb13d45bb8b8302fa15d498a85871a7508ce182823290771ac428886d716962b8c0e688650a6a20ea432ca1726662eca41dc4f5175e2edc0be85751a651ac62888039252600cc169883b0d62219444e853509ea225498d889c90771e4c52d80dd1075144601c90c50a2121ae06c807c8a2314442e58587165914462e58039252617bc1888b2510d60db416e8675163a1444565486789ea1abc6398259187e35c46a24721870a032415d449180324332228d1bd015d0d7e01c802d119e13f41ce8d3f1c1610b47f840a1803e028439043058072019c1ce846d1e4504ee182813a861b2c4c6f58866861300e4016830c860b135401c802d00ce0e747588ca706c20c1423382bb0782111421483fb0612114406a413b8072019c1ce813b1a7e13442168f0708c210041af84912181172e87c8038861b0c349144395805a0e52186c42d085200e42e5830c8073161c01c497386d22a7a01cc039145600e4190496ba4762a7a28cd15d0a310c8606e8a9e85d30c84174930b07c5255e4f180dd14bd253e74282de9293035c4ba4947a442149a4a2c22f22523b348ba4483a43a120c01781091d591876714921d048615ac267932504563f8c0968619087a153464b861d1cba099a49fcf57127b08ac7b58251058a0a4213cc13104f124c612c8d468e4315ac2038c8107be470472c84291f4a0b2464846ef8a6e2d2a34cc4070e421a6201cc6ef007222f2377c0391f991866121801d25f208aa1c7c1771a250cb670a824509ca08b4156826705924514887418d89ce469201cc039065a0634169853919da0e3a1a5c6ef138106361968039031a057c2818e911a864c941a5912904fe1864471c5370c3e4ada30cc619157222de06e8a468c3313d430c8a0103ce490c61582430ade24dc06c89cc8c3313d412c91690b07037453c456d81ae09a2196c039068e140c30c832d0ada22da196c32d0b0515162a28e15048a13942cc914704592326953892a8d6724f450a46a1977215c45de4619807206340af84830a0f141c2a3c93501b2272a283c0dd2509120e1218e41003a08ac156826705924b3c964815505220074121843183aa44d21f3c9b304d315bc464415b82b609a40ae424984921a821c7c5031d2210c41f3844c807300e40c68347046708cc3c9928e814f03741194039868e00e42838583014e186445e40a7814e00e41a388b6860f14dc2998b50814f00e47d8843107be029c2418b9907f61aca177ca490ae22912053c0390ada186450883470072029c218856d1f620f7c241818d149228040f3838f060e19cc6188eab05dd029e21882d3191a3b6c053438f883211ca01cc039068e140c80f8050807300e44718547071d232e06c8960871f16bc1a3838f00f9151e01c88e30b5e06341a3850305b6151c69d88ca8a8f0d1c463807d10ba234c27a80d9125624ec2ba854691c700e447182791207215c52348e3807213f41698da90a7a0b4c2bd84fd0a1a240c13c88cb831a232c52484f5261e1f1c50048cb919615d406b89b49197096496387a381ae25ea25bc0dd13c50e3e06e88ca81df1e8c525403980720d1c03e8e0d118e03ba01cc503031a057c1a384b7007224c44f14039831a00e425b850305a60e3a292c5370a662b721c7c4e9071e278426d82590a7a2c242b792c715b112de0c68039096e0b4c28185248f4723ac5208a4f02fa15c498b452589d2238c26d853d18323044278817d094a2e242b89314896f140c01c818d05a614942b784b68a8f48fc98a8deb02fa211c68d87a2896f13d427484db0a6214f435787c7096e2dda292c50305a613d427484db0a6214f460d8575261e14943e382591405149627a92c71a2605f45bc43258ae226ea01cc18d064a00e449f89e0871f14cc58543258a4a0e3c6ec83250002151c70545a38b46284249ec0d71315168e06b89868073168c0c6893d0071070646681c080730d1c27e815f126a036401c493d868e13f449e818c92830f8c8ff83de8b47186450885a3031923362b788cc8b47234c1698a47148a292427a85a30ade4c3c3d28deb18e6189c01488491afa1af4500493f868e13f449ec15f1263037401c49298aea15c45c248c5918a306c2b78c1c918b) (ReplayFast.packedGroup 6 0x31c03392690732152208fc793096e092a063c07100fe015c01c92930b96020c03e80c70b76029e053853701ba23ac525884d149e15c46f540c780e21e4c4ab40a781ba2812041cacd163e21b424e8587165d015e03f8071169e2ec45738bb900ae1fdc04184f10f262ef43878622810701c401c90f9164d015e038807f17722b9c5d88b4f00724a4c2e5887f164e015c84884f1237e2ef203fc07f0b5e01c404182451c2a08b412982ad0b96099c138856322a60f9435987491d5e1e3c3d4408380e2291c09d88c680ff00e40258f2100724a4c09d807100fa172c59f84b70f2604ec0388d3b01ba2814520884d149e05f403ac2811ced01c601c804b014e01c403a808300fd021618888668107057c01c802d09fa48a4194820b09c24874169841b06be30dc709897309b614c427a8083119a1aa435286891882021419780d91071021649d8925042a209a041c4db0a62035c27a826910ce037435283110f5e20a203fc07f014e057c0388039005a0b4c03a8c37010a0c0408f83070836020c4b9815f010a031a08fc07f00e201d418080a702be0214182811f153e03743cf8a29125e31dc516411f80ea0c04053815f010a01c401c802d05a630dc11a811f0a6e280208fc4f5007200b408f841b07c60f7c22b83e5035243ac2b7884a823f07bc18180d91392047c4e64303926e15bc1814235807201d403f80710602029c0af8085218e09642fa853701ae1e0c4be823512f10c0601c802d05a630dc1808482810b350c196407f814e057c0388039005a0b4c03a8c3700fe004c04283af1f8e120c183841b12e6031e01c802d05a630dc24184f51a76031c46681ef10e627241b6887318aa290a181c873126507be4238827109614941fa8e7f0bd9029e03a80a7007200b416984e1243a13f446784db03de0642105c4010bb5020e2168429007200b4033839d1f8e3e7c04182bb0782418a053c075007200b41698c37014e120c3ea40a7807200b41698075186e029c1808190823f15bc439407180ea01c4270921d0b4501c61818039005a0b4c03a8c370416120c08f815f065a0c1c20d8070860f00e41f183df1282118487f900f0709082e105830512d50c0e105811f02be00e401682d300ea30dc0098f8d010a0ebc7e38b4509060c0c5cf8a0b17361c3c20d8930841701d41a38307007200b41698c3709060c0c20d820b11910c0e1f190611281082e01c802d05a601d461b820b060e120c08f815f0a8a0c0a183c039005a0b4c03a8c370602168a038c071254e0c0e0af80d700e10c0600e861c84170d1c08f815f007200b41698075186e004c7c683af010a120c4a0841b11920c1c063c2590be9021601c802d00261f941d782d3186e187406384cf1ee208dc8a7820b07be40246e280848417004c2678f71046e13547148039005a1f942148303194a463c16780c91b8e4792063c039002600b41698c370c3a38a41d78f8d24520c24214846322860434261828b10de08ac11b82cf032a031a100c0d914c507be270915d0312385c6b181570bc2149c10082cf047a445a08fc039005a0b4c03a8c37023e120c2d1411f807238e4053ce2922ba328c167850b1ac501d601c804b00e9020e180830c80eb00e401682d300ea020c0af80a709fa48a42168329023e07bc01c802d014e13f49148329097a0d7c041815f05a61e4c382856b1c0e0b0c1f2827f074e17bc6e585390622145c79782df03ca19c43398c231862364c4ea86d313b507be0538039005a13f49148329085a020c0af807505a61b5c08fc3a70bde05ac0f740a78106057c03a8039074e17bc2c38d41062237141a283c5078610b425e811f014e13b44a28d3b0c65029e08f80750b0e029c041815f08a61444387809b09ea082c28f80d7142e1bfe2ba923e8a3f13d498c898c841713d43cd87f904b24ca208fc0391a8201d42f78dc5068a0f0c2c383a7014e020c0af820b023e1e4c4a2851f0f26417c27a87ed0fc215d498b46b18276152232cc575177517663cd80d70f09166e06e879a89db020c0538793060a01f4154c0dd10b9047e4aa87c515ae047c4ea40a78106057c03a80390b5e39f41d385ef0a06161c6a083111b8a0d141e283c3083610b425e82a9128a13b405390a9016a478c31985310aa9029e03a80830b5e00e473e8d4108360aa4276858710ca029a28fcdc5068a12f421683c5007201f423990a907c202d41f280dd03ca34544ff44ed89ea057c10584530e1e13b437f85751a6648fc3b442a98b5e0aa2286c5750ea913b657089d70cb22b92105c6b10f262b42041c075007200b410584fd245210b41948083074e05ac0c841ef897a121c2a48da91bde10040f791d50a3e25147a28291040e156a0b5c4bd007200b473e84031bba341c24480032381020e1058083007200b40b543278b36285a0f7c4dd080209042cf4083807200b427e9229065212f4243835f0a1a0b4c04184630ad6381c26191e907ca09fc14581ef1c8e1e1c1d385ef1b9614e418885170ab207944a786d3165907be27e802d24de096c42082cf03de1762105c075007200b404e82d304160c9c38085cb0f862b3c5628ac91162274c29a84ed063e1334737867507ca3cac1ef83e106ce10b43a98ac708c23d7a3a9c87301ba035c4308e431992254a380c327060a01f42e58700864f161c1934549927e)) (q (ReplayFast.packedGroup 6 0x12d420746d5805a2822368c02d14451b3651d88250da912a606e84ec83eb07e40348f1103ea14ec282825b059e12a429346cb8ae228da362c8b304e6230235ec0df0b0e287a358cbe50ade2f8a355c32925cd1a6648591af0a6a1154951469581be1a46500853514911a066518eef24de096c46846418c8214cc42d4641901614d43f0463381b620da316c0e11389188e0708a8c8c274a640038ca30a7207e414790fd0c263f8a05ec0bd179518766d78b8c852713bc18b82928ac718242b183e0864719dc341832282831cc40a04601a0fe2b62216c42d15b117d65a58535176d17b627984ef112d0f3633b8683062e0f34886404b80962f822f0c6ef1739176e1ff846d1e261a5442945cb89de2aca2ddca790a6a2aea0d4c4ef035116de8ec92e319f916be2e885971d4e4512080c3190201158e806848d08ed15267ed81ef83de3b922a2c4e30a4d0c1676283051e2514a6298830682d748140b5452785aa141475c452589a24692288c2d70d7913f62248c908987205c18c8bb2895b2d6c1808b4288cb14146d84439861211b42b08ec488430374510411d86da04721ecc1cd109106c61f181b107c10d1616b8da8826b04d426d43098a0a3a420d8c41b07ca33120c5d26900e904d620283df080a133c36883090c0101d62328ef300ea021c282866700a101d603a80bd81be287a03ac0bd00564a7c9448075026a062c0d882198aee18b20d8c539005608146ad929f09fa18146a981771e4e094c279841f0b6e1b1462c90710c0a3c9c12982051aa6124c256821f016a0e1c292418b80ea02f46a98f2700564a7c6518511108104d679382530a0a14e46a9820500564a7c83c83450442356c2ac8605070e04d42bb8b80826b00ac94f8525170102f603a92890a4e00ac94f85050872021c29c8d531e4e081404e813507b2095c05e84c3031502f627484db0a521b940d88219043e088437086dd0dd6073405e41b1892640d411386e103621ba212bc53717e5062e015929f1cc608148e18d530842062c12b84ef1821108665182cf1dde48d21ecc075026a354c0bb85391e4e00ac94f8ca3068a36244208493050a3bbc11885dd08ae0524327869109860f6421080db24ed0f661ec80df24f104d67938253010e14e4102802b0aee13cc20f81351ab618142db86cb0d5614dc84e41359aa605dc79382530a7200ac94f8ca3068a21042498285046238c40a48605026a1922293cd531e4e094c2828539040a00ac94f9079068a08846ad85590c0a0e1c293932c8a53108452345278aee1496279841f0b6e1b343318f9c8a233bbc3894257899a1cb43318257112e35ec3b7450b862e3f9a261c57301be292a229c1cd112910b629b8af484af107c210884c80eb3bcc0af842d010e095c91b815f085a021c12b85110056114c1028f271aa605dc8e182610a16375c26180751089147e148851d8536325a288c15f085a021c4ee82568a17017c00b927b04260b3c11f923089fb037c50244ed8a0a0142261c08716c112de2779200894314d4396448381be2892229c15f010e10b477b825784ae0142216c0870a0a10a607080508803036c06f893a879f037c51843c58182003c02943c3878a037c1e143c5925a036c50d43c381ae26421cec5770af22f721cacbff0aea30021afc7f3248e15c4606434589fe1472197c9470a51021e320850500ce0e8410280871eb10cb64ca817181ae287a043c02b0166021c0b8412b82560f82194c02725b10c9642782c086470c5c75e910c861b3b7465b416b861a150c0b5423580d2007c2038cf31b7a32048f68467256a08d2186c2f509c6101434b8dbb1b7a3aec233843b0613111c06a411b8f8e046c341872a860f0c648fe430588360f9466040ef863203ba181c4f70de50ac6001800109420ac405c430189c64692174c93d045d0b6e1fc872685870f8434083e284d311241fe82391fa108d678e8e5908920dda105c53b00c63f6c7728e33088907be22283fd233906a618e920682d7101427182f3233904ee06c895e823f03643bf40ef8aea3bec71f8e6e818f0db41e740a7805a0bd4191805081430db429b84cd1cda19d41c38db31e6901fe0e681b880af2cd42788bfa809714dc5b7403996662ffc2788b36805b00e4016922b0072012c02b407181b2028202bc05700fe01c427380212216140c01c802d072a20c4914407f9c5a00e2038c07f0a0601c2050c77b247e249a041c793055101c60388057007200b492282db072a0b0c9338dc7127d01fe01c8d2900ad01c601c802d00ae317417486990e2e32040508d0080af01c4523807110ae015c01c802d09fa48a4194842d00fe0e9c0b5407f80ae431401c40578072012c03880570602240a02bc07f00e2015c063808302be029c0d4811f0f2603bc358880917da28bc5fb813b133d03be3c980ef0a6e1e3c39a879309e248fc0c0c0d7064a26da08fcb0513c625843e88f151619029e0638039005a39f40538067073a405c0b58f5f070a0f0415d40a780e2031c01c8e7d0106015c03f811f03de029c404871d15ee2fb45fb8bf9030215c48b740a7807239f4038807f00ae020c08f80a700f907be5bd8b6910ee2e2427889290a6637aa041c0710106172c2b141a996f625fc3f58a05170a2b6c09dc3f520b1020e02b8071007239f487c8082818f01fc01c82d30b96) (ReplayFast.packedGroup 6 0xbb22f2c6130c5510be1bc8e951d2d09d61648e59025a09d407d406b805a00c40358cf2808f101c00f83df190210ac2178f91098a0bb4244806b01ea011c67944ad86660dcc17642fd8bca1a4211acfc9080e007c16883e107be126c11a8c39238212242568472846b3f2420383e107be126c20d91a509be133c22b83010a4a00b400f928d046a11cc03e84bd090a0eac17683110d560bf430146ad911215c4442462b8d4a18ac5e942fd89ee0bf433c86830cf61a7463986a70a261ab469889168a2713dc0be8e8d1a96144a356cbeb0ae22fba355c0dd0e0116ce2d980e11c89192e0188cdc8c8f03842d3461399a23ef22cac6cb1475164e1908a268b1b05f42c6459181be46da2c7c253076116360a48e7f0761160e2718e048adb1d3c473454789e213dc5e9452181c22dba28dc9110ae22452286c5730af2306a284c503085113b627a84f717b1136e5e88a3b1d523032256cc39011904c60af84f502622bba254c1ed0ab5121e1688c8c88cb1ab494642e78a660b9a22ec5410a35115601684ac84d30b241344439830e1172211cc951339105e09e840e87b300b479443c78a0a2342187d15d061d0f160168dc086bf3e541af43bb804a0f12124c4bd090d022e1e0808a8337066c12440558286015203ac07500e502ae27c80aa85ef12f41e341358a7a0b5c271917b02c604d2179c4f901090b9e2bc82f6855f0a3c0ba429f8a763b5214ec4f905aa14ec6d44277871a3142139c2d70a76140426d8273233a13041b9836284e70fe4173836284530b5c27184050d2e136c1798dbd01aa43dc6dd41f5873e32220f0c3fd1cb106de6398322810b10940428454835b09dc1b190030889069e29991fa83030b5c7e085390a0211b476285630b26403208dc537071a046a098c4f709e62b32077c27301dd02062868b110ae22c32039c05513c24a2c02ac055010204f41398fc90b1e2394132822f04fe4a7c0008fff00e608c4982850903c21684016859119f60a4403e842f0b8e0b141638203205605dc0d6852103b6156c0a483ab076a0eec32580951862208c0dc80dd0d8902060408055117903f62ba84a081df184c0fa86130e09033e4638fc880ab3f2402a8265045e09fc94f80011ffe01cc2c181af0b1e4c1409e81e10a0a00b494e8591052213b42e3842f058a0b1c101902b02ee06b429090d503b6156c1d583b50776025406e83d91a9902ee2b6818080ab160c7e486e10102015405d84ed0176291c06784f301de23342ba82790b29033e05d8a4709e60b5c0678ed7148a15bc077c61723f628aa067c30909d204c42a340bb8a4e103c05d84dd0382033c2798a46819f06bc3488a491422128418380ce817713a4556854680ab02042c18fc90dc203bc2768055045206bc34880fd148e49ac27980ba81fb12dc70e82c10175015607781af061211946c4805501fa115c0d3841b07be101c2a341a7896e45cc5178a2d1452069c3cf40fd805a3ca4305930081df06bc28284390a4e14ec2a2869109be12dc0e086a9186203bc20d83df07c644041fc82e708ce3f6c1b183d9000e06dc93781e51e7a356a077c52709be06bc34884cd0cc628f45248d7b0942033e35587a481033f242c186e1010212a4067842501ba2ae2067c40f035e179406e8527081e06bc06783292352035c07784e9095e07940db8c31082e03f435440ef955a252a067c0cf09ba03bc07ec4f3157103be55c8d05099a198c2c68a88819f13a45568ab909e6035c4a1895101de1df2040c0fd0951015623291430a72328c28282d7004e1a0468c801524de01ac12d88d1229e0a148f492a908c60cd402a8081019e33ac6e340fd9f92160c28286e10872149c29d854509be1bac07e841b084a0f7c1f19101080e0b9c2338fdb07220d84003926f1e7a157c0f28c19053a0a7c2b881af055e09fc1168231050246a432342af9856037415740fd8a4e137c37080fd09e60a7e27780dd156503f67e485050b0610e42a2852709be1bac29d870f046203f401386ab1ada3dcc0e688d101ba052c06b823f18b2253497e895081fb3f2429384df0872160c0d78505053e08bc7b58291058a0b1c10180fc853f3f242c184390a8a149c26f86eb0e1e08c40d782530e260b2c150829f047e1bbc21180dd2352052c06b8c5925fa2532389c25b04c2151429d8505059e09440f88407003e0f7c6de91c11d9a04b42ab806306f240f2387cfc90872160c0d7822d045609fc130825b05220b2c14d8c57229e1c3c0138329002a42240bb87648e1f3f2411684390b0606bc115826105220a6c62b8299059609fc2a286ef01ba46a406b82ab1859108e06e8ac108462afa377c063003635ba375c1af0bcb03742dd45838b0609cc500858304e6163c25445839f921b8401686eb0b061bbc2768705140e281441d85e513f6117c2798cb48e0b141401681f90a7a1c1494d83df1db6394c24f8f0a8e0b00b41f191b51e511c064698a2a8ddf160c37581f51401160e25486eb03ea160a375cfc9081e13b406e861314011ba62b791fa8dcb24ec2ba8938817707048fd80ba8dc33f2401686d78dae287a36ec02d143d163e132822f027a07847ff852705224a74101912b1842163c815433981ae0ce236bcfc9005a12c606e8a9683eb141477c81f5204d103e29c802d08da3b1490f8f1308723ca46e084430962))) (q (q (ReplayFast.packedGroup 6 0x10f419f8eef264a0b3c2b5812d1c8209fc121801d192e06540aa846b839606e48fb8664867f15fc54f421b89c20c845144095808e4874237921d007215bc22a809504864c941158253043600e42b7805d048608ac129921d09ca450c9928eef012a115423582f509c2134c264804702360ed447b8c3b0a9a1fdc19f831d02fe3a0c2be8728876b090c115921d264a3bbc19ac01d227a4a0a10dceef048600740238b4f227a4a043ee831d02fe0cd204ac45500ba11ac2b5921d09c200e4264801d0286011c5a48bb104863bbc992811b227a236c1678f6300be086c04a8c9b076a455222ad21d09c201747779325003a090c115843d059e44d42248e4102be1154035c22b087a32440ca806b02a911ae2b5921d09c2139401c84c90996011c5a28ba104863bbc992913d24860b3c4768563089a07cc234842b08d5017602e921d09ca050c55b80e1212d11f60708a7a80bb00e42b9856f180a00e42b9847700ba48742708ded003a090c89e8f8303af3d8c24a815480bb487423b805d085e00e427284e10ae62fec00e91ef0836090c77791351d8e3b8a02ec0390ade15cc23b921d09c2139400e86b100ba090c7778e41227a3e0c0bb82cf02aa075c035ccf900d511de90e80390286011c23b85730df511de0238039243a1394720828b04863bbc8e384e10992132c00e8bab168e44f492182cf209607cc0358221a3ce08840aa446b815213121c7c317036e16942d6901486cb0db418b91ef1b72310a161cc3b120d01765ef836517c900e60af803900ba14fc0edc46d243e3c4c7708cfd0ad6487412191e525c211dc11592c91dd9017601c801d008e48741218e411dde3f8c14581db071e01742f088e3005a084411582530286429485081b71e3e4a047e182c304ae19fc30b41b7836e347a1c7ce410516090c115921d09c23bbc00e83af005a11f489e90df089a4a0410683db01f1017601c82430456094c720827f003a1abc313805d071e3f8c0168b5880bb00e40ed921d0d4e308c35786270b1201b4121822b04a63904145827f1fc6138416b801d0286011c6858faf23f607940bb815503963d8c0dc92c9215203cc044856d1a3e11ac474918500b911ae23588e08adb0b5c84183070ad91626121822b04a6390413f8fe3243a138401682d70b122d4c5e08c7d1a3e23ec61d87fa8b13090c11582531c820a2c13f8fe3243a138400e83af008e3ebc0bb815503963d8c0dc8fc316ce2d8c5a282c393f619fc5b441db80723904145824304563f8c90e84e109a2133c777801d0ad600b40a18047226a04b421e844918660b3c1f281db0b1208442f082c316ee14dc85042c3862e0b0c4288dc70be60e1c2b4855483b713dc0ed4589807200b402384cd0cea1a2c2c48bc30abe2e422c4c6a718460074121822b04a6342c7d781e502ee05540af812e83b700b427881da8abf10bc6f443a789d63a421bfc40918b506d63068116809700b450c40398286057c687921d09c2012c1a381b509e213dc01c83a7216906d602585871a1e2f2c0af8e41243a090c115828b09c2012c687827f051e1194176837f1dde06d45fd446580ce0e842c48464836b0c5c129801d02be243c0f38d8f0cd6196c32b8387242230c435f880f036a1154307928086ff011c5d342ed9c820a3c5b741df8cfe2dca097ce4105160a3c121822b1dde115417681de809748742708e41051e09fc121822b1a1e050c0af804b0abe13c427b8039154a2db485a837f146604bc486455f803a343c1218e4104fe0a3c115804b0d5e189c129838f16dd144e1478e40825f1afc09783870c7912b689e92808947090c1158253003a1abc689862702ee388c0aa449582ee0d921c7c1b903960e3c0aa44718c0e2e3a232c471059a099a22ac01d10dd0e9e27882d30b0e0e9c5ef442f86da4b9a1d3c4e11f810dfe16985390bde0e9c7e08ced20d10df67b1815886cb0c5c27b85010c120cd41298c870b8e106c2e68eeb1fd50cd627b8faf19ee194c20d869d06c90cce30480a90abe32a41d584a30929045e08b85fc85db08748f342c18856371c1cb919722aa0bb211ac7932519084687d8b58821f017c1be80c481f714e47c0806ba3ce02a48424047808e1e4c232404f883631c2023cfc9031a3f2420382d107c20f7c24d810f008e013c61d8e7b08e5013e7e491a509be00b42a3928d003e3f24203810f234a0f8468082ed07be126c239848901f608c4188830109be08d403e8d3b083600b4027806b04221ab48bc828104eb037451242119f7a19e433e8c5918620b02035cd3b0bc9013e7e48407003e0f8408783df093611cc24480fb0462469468082ed06220c0426f82351a76106c26784570a4a00b416c85e504ea013c22a857116bd013e7de86790cfa1a0c34e868918e60d441c3851316ed011e0878fc9234a137c20383df07c2126c016804700d6371439c8fc9080e0f841ef810f008e013c03541db8bf2169a035c49b06fe11ca027c0471f92469411a810f080e0f7c26f84cf07c2126c292801f06661edc78483350912049407a823f009e025c0ed908504221562023c10f1f9208d40af806b021e3f2411a804685831ae4973427596d615c45b34047880e0f7c1f0849b058211cc25e8046821f3f240878dbd0a4a10ba087cfc91b7a101c1ef83e10936007c72c8275089211141bb84ad021e) (ReplayFast.packedGroup 6 0x1ae720824304560ab490e84e10072057c0ad806b052106de5a885711699056e01c921d1c82090c11582ad02be0074270843d05220b2c14c908080bb139402e81b702b5077e03183752031076e08381d6836f35ac0db41d78976078202ec05d036f33f47a78409049e167a0d5c2d71915066e78e9121077e156a0ccca9f0a661f020cac5290d3d05a6016803082b70074127815b06fd00a60af8029048605a493f80a1045a08ac144871104cd05a600e8243025e08b4115815d850644d413780b6825f12440ea80612072134427081551d860714115826d25023bf205bc12f2269028600e82c9020a10c4811408f8966126c61240298072007401483af0a1a00a401c801d075e3912014c047005202dc04784f109ee161c238408f8052161c05b8243005200e400e804701422d1c5d68b8d0a6a490c4778cdf141a1fc40ae8bab1fd2023c5d240b78052028405b84f109ee161c3038bc8816f00a42c380b682472d545b889fd03be2db205bc01d014202dc0148cdf048600e41168cab04fe094c20a8b6f22d2243a05bc0a1003a0ebc12180290072065430380b702ba048c0cc87fd179e2f2450d825902d106660cc8813101a19fc3d04199803a090c01c8199033614d46068fe91801066e18c86a7099a19ec9088fb517fd066600e8243007228ec51c8a330a6a48447524123979a204451b8c091fd22ff205bc0a10c0e065412180390246066489f80b68333490c29a881517a228ec18c86988247090c00e8122816f23f43ba8913016e22e20cac01d04861f8c3038b6d19ea05a2050c0290142161c3038646812b037c04a415d803a337c1218123845a32ac89e82630a3d023e29d808e814300e434a820f0486028411641158a6a120a050c27f0945023e00e8cdf09c2066c0ae8c97054a3d641d084f9011e3da204bc58716a902562c389f880d7007416582c9049a07648404029803a0ebc01c801d008e057c014921d09c2090c115822d055a0a4416582c903b2048c76481551866113c0d58413009a122c04b405d803a09340ec815c80af079c31040298072011c90e8d3b00ba01ac04a842f25ce1384267815f022a015c26686751e6a2fec18b831f1796203c01480a0822b045422c858b232a13c460741158072031c2788c12812b42745f0406b808e00e490e805d1a7601ac5d380390286011c5db809509e223c204ac45909a2133c8e28387048608b413f8c2b1aba17aa035c143214d01765a58b6f1a762d942178b8308b2162c8ca84f11da100e60af921d09a201740ed805d242a00e490e84e509c20174720828b048608ac77784c90996057c0358095248604542328243003a06543ba8911250215bc89e8912832b090c00e857306ba12b43bb411589ca007489a843d022a1d2c097d0e9192d045648785731fb1025601c921d09ca0bb42b9847c80d711dc00e8039243a1394270805d048608ac1298e4105161324265815f02d201ac9218465121a15cc48c406b89c22db42b98ed080bb144c02e921d09ca134c01c84c90996007404a802d00d6090c7779325025e0654921819918764a044808fc3022906661218039243a132426592431dde139400e81d70ee615bc401913d059e3d8c0f98220832b00b43ef8b5b250215bc7e18b5c80d70254016806b00ba487401c84cb003a090c7778e41264a08ac13f843d059e04bc0cc819502aa072c0db82090372199433a868b0abd08262d58a72836f0f7454f4199805a1ffa097d21d09c201740358095048608ac129801d005a05a45e9409580ba487427280390992132c00e8047012a090c7778e41051606dc09782092502408c9648199068203cc24786690826112c02d42098fc61ff49218c4d0ee904be01c921d048608ac1298e4105163bbc27284d30992132c00e857303ae30ec9409023227a072c09741d78fd220049218c4d0eed06de00e8039243a138402e806b012a090c11582530992132c0a18169036e2db45e49243189a24320dbc57301c22972097c21922d60d7204ac06b243a00e400e82430456094c04a8169243a00741218eef1c820a2c01c822b087a0b3c272815f025e203c2b980e10f7904be0ca815519f204ba0b4cd1f2422196a04ac4e109ca2fec2b98c0e80d7017490e84e109ca00e400e804708ee00b45c9856f04863bbc7209325172a44f41da82cf226a1124035405d8a26487427280390992132c00e804702be01742b5809503ae11541618317048639047779325045609fc12981b70412046c10d816905ea4a04235902282d3090c11582531c8209fc90e93251dde00e426484cb003a057c30c90a904ce072c9648169037203cc0f286610cd2419405a42f58eee15bc3bc420984860bd427084e509a61344267801d066a0cfc61d9281059a4b3c81192c904d20824079866900b612e419e83b70ab10cfe92a87ea866b090c00e913d25021f9a161d21d09c2139401c814304360b0c2b78a5d01ba28fa161d0af01ba290210dd21d08aa3bbc9928243066a08aa0ebc09500ba487427284d300721324265833f0436075c2b7838f16ce090c40392430585075e10d833f012a017490e84d30072132426582431dde4c941158253036e11bc92181d7101230ec48441d78486007489e81d688df090c00e8b69095a1f8210dc21b24390cfe04a8039243a017410d83170992132c00e82430456)) (q (ReplayFast.packedGroup 6 0xe847ac829f1fb6119c230837b05ca0fec1ef90f701a9021616b81628107026c3c9837f05ae02c461d8083172e2e5437f87ee81070b5c0588c3b04f2026c359879301060c9c26e84f90aea021450840b184f2026c3c9837f1c761acc07e832681071e4c1bf821901620a942ba80828163035c50a40ab804a131406480b08153068c3c980a90a7608a2054c79302e5013e04782d70052013c0378067023e0dfc0388225015230ec1cc90ef026214bc1d08f5908c20e141de84c10aca02ac80440a986fe00a403780710152089208fc04f011e4114014806f24464644033853b0a5e0e847ac846706e60ddc17291011b8a133c36c80011a0d013e047804f05ae047c61d82250f2601c41bf879310f612845db41318f261abc32881310e8e12845d9413190fa20b48358878823f08943c9807106fe02a691f87f4810748fc2ec40718d4205fc32c404f811e0b5c014804700fa013c61d8083005201f40238071008e020427680d9106612844da408181b20f9a038c02900fa04c4040802901b21abc3138963255a3392027c029011e01f402380710f2602a4465813b008e1e4c6c480d900522564027895a81531e4c023811e80e300a403e8071015102ee12a82ec80e302ec02380290262020401480dd00e1047e014811e815302a40ad84f509ee200a0adc155008e10620aac15502b502ee05d81c1247e13d48d940bb808e02ec91f80d706b902b63b184a10f5502a601480810fa21f2401487cf0fa61e5421282591a8e1f2c26f82f2811f02b4047806705ae02a40b1c409048e2ab472a839924b502a604780a90b4502b604780a9015a019c16b8c3b21de009429783a11eb2118439040ad811e019c0b180ad0a7615220d1c0292519058e04780a9015a06bc065d13d00ce43bc014815f0a76140429783a11eb207bc23084c10782324417181dd057644540d18001040e032c72c40ad811e02a4014806f03c102a60338272811f00a40fd879304660b5c29c8fc10a02362430481630ac6023c22683db08560b046e3800300020e5c05482f7015a0aea161c4e3080a16ba11fc8350ae220da04dc02904f2026a0f0c3f903e6176411f923e820716bc20d81e104fe17a42cf823102060bd416185f1063d0b0e75b91791106357c44a410380521f34014895d13c22bb40818b0083c308bc11685bf048245142cb41bb83c2035c0dd41fb85860ce420081fa87f300a404d41fb85ae30ec11281f3172207ec3fa43398586496416183f908060b5c61d8047079210bc20c84f70672287a217c547083348fc17a4403808e08221fcc04700524a42161c3f90586100613c85a285870fe40f9887b176e0894250823f89ee2e42112c02915c507ce1618bb481970ff420184c501960b3c11f822d1cae325a065c1f30ad2032c11243f98a0200a4023811100a10fb690d83ff07f21d421bec0db17f50c6e1f88426857f0b5410d41f588ce07d2126cecb0ab5073e4c0824c836b017c83a419788ae06c208bc5410eae0a3c08b831b045a08dc0a982be822f15041478757022e153c7f181c3046e073c0da82ce803300641be415989c2065c0ac821d065d0ede06b89fa8727139429c8392876b0a2c0dac53903690e4e71383ae871f036c1c0c5730af226e21bfc4f509ee2e521bac57908010b8e29d852f1eb20e840f9848505c615621aec4f51bf50d2e1f68c2e8683269c2b889a4867f035c2ca433d81b622ba19ad235180507a627b81e908150c7e4d480d714790bd63d280d70f150bb644f88a082ff15ec0bf42c38ae22eda152c0d7142d09562b8856f1145023e04791c880530a940148254834f15c40d342b98a66117c62142ab9c521504147917d1fc6091411b845d05720b3c0e782be854b00a408842758a7a3722131c5351369093629a8bda84431e8c1a5421b8a76372209cc1d902720aaa0b3c167174508664c2878512563fa44c5420f83b2178c06e892c8413076415580dd126e15c449d41e18f2215c43c641d981ae036436341bb8f5615c43d3412b9f5a04aa0dbc195005a4a6c4a0419587c210641ec417f8ade1a820b3c571173d05760168fe082b7207c2ba881c825f04bc1f341558ade15c4410412f81ae0702092c56f0ae22f72050c02d132a035c36e406b8c6a176c762404f82fe4cd2026c0210c6901160018ee080730654266402980524874016803909e213dc96040399c82090c11582ad00d600e493f80a11a0500e603580291c82090c11582ad243a138426884cf00720b5c00e804702be013c61d812505220b2c76481d924320554022804d19b240141c08e2b255d013e014802d008e04bc5c88047007200a409785f500d63904121822b055a094c13f805d05ae00740ad81b7248605743a5839925c20a4414c90a902aa05dc0268faf0cae30c40dd81e5009d057647c857111e9056e0238039025e17d4720824304560ab4129801d1a2605dc1c98154825f00a401c805d005a04bc0ad85e304ea15c45eb415b825e00a4720824304560ab4129802d00720074148829902aa05dc68990dd17b504be03580291c82090c11582ad04a64874270827f007200740a1829105360a64079815502ee013485481670cae31cc61882fd1a2604bc92181bb02b607943a5804f816a0e1c0278eda82b73ce42b89020825f428c2b8832316f901ae720824304560074035812f02b9) (ReplayFast.packedGroup 6 0x11041b38315062619d417083c90c72027405481cd0a1e01e403d8179017e039c24084bf0c7d02a60548858815700a403784f701550396978882f0af220da01fc03f01b61c62055c67500ce14ec7ac844106ce0c5c17082d5053e15ec1e883952126381203fc07f005201bc27b81af05d2094c05581cd22d604e2055c1d9047d01fe03f802900de0e3c1d0852f19be00a403781af0156196c17482531a16079415840ab9eb20d9c297848500ce0b640d7867505c20f9407290ef07be0ba476780ab085604ba072d05502fd01fe014806f037605ec033802900de13dc29d869f0c9e04dc0ad4057809e068c02b80e509ee01fc3528c59099a03ac00b8113023503ae075807f8f2601fc2bc83ce80ff01fc13c8592823b05d412387ad08123d0203fc793064201fa08dc4f70de604a44028131120903ae27b879317ea128444640e580ae25ca03fca2d0ae228c202bc04f03460394075924d04a605d413f805703ca13dc92480e304f2046c91f807f023a037c1ea8387117a212462987a4823b1e4c27b81e1121e04c4407411b81d609e427b92490f26059c075924d04a6091c3c98029023615e40b0889d002e04740908c3b09ae10a2090c5791035046e0758279249a094c0ba827f00ae0794123811b002e04744078175249a0ab493d411d82f60c6489d870a82371e4c27b80291ff606e4735865f02f6203c008811d024d044e0bd831926561c92080c17b020101fe27b86a518b21aa461884cd0d1618e40e68d3318520db403c807b222201fc6cf814b02f20e2405f811308f60a54314812081d703ac0ee811b0f2613dc379890f123a0b9c490411b89ee00a408d88c71179077607581dd0f2613dc91f81e7025204c440c881b05ce203a0f3c1e1018e226c173889c83c3301c250889083bb13dc01482d7093a0c1c0ee8c3b118e1e920eec02925d201f20b0c36d07ad03ae3c9850d0f2639143c98029118e0bba072c04f034603ac09480e509ee48fc35787c70f2622b44da878b094204c4419412989ee1a9462c816081d7013c0d180eb0f2603f402781a301cb03ac094403f82f60c6489c82df01ca03a401f4167921e15e4490412981b604a2093c8910af22272075c16709ee046c24e86f501d647f498a831102ee049c41988ad22061e2a093c4f702ce03ac98a817723fa0c4424e811b01ae22f427b92ed22061062075c49d09ee046c07582d70af61e4c45689b5106615d461d89b30f1605ec18c913905be0f941ef841b086e26a484985ae81d703ac27b811b205903ae16b83c90f2613dc0ee8c3b01ae1e9452487430e7e05ec18c812701d615d489c82dd05be0e2c1c4867906d60fc4213929683bb1274977417f87020d020b9c0db067d05c661d883282cf13dc0b383350d5e1f1c16b849d08324bb461d902e82cf1e4c10440b1903215c440d40a981b2103202bcc270da5013e058804f0c3a380c36a404f809e02c44798303009e02a405888f300ae0b54014928d0f260a7c0f9405789ee00a4946805702fa2eba02bc79300ae2edc1408a88819331642c640b1815200a4027928d008e02c4064816702e24c248228bc901b6264a0b8c793179615e45ed4167860613dc0f38029251a490c1188a83008e1e4c014810301fa1b6c06d880f1d663fea081c79301fa12941be40fd936a15e44d140c9808e00a4946810301fa4c2482280c91325040e014928d09ee1bcc27b853b0205056e44e8571113504ee9218231094a114c36d4103a486011c3c981af005208a4174825304d645ac8b4825103960734150810318d22272081c57105022ada058c8ff0162411408184f700524a343528c590b1a245a081c04700524a343c9813b00524a343c985790aea146c2c18912816302c40148047251a1e4c81840b1816206bc0238029251a1e4c29d90450452245c2c782e8816315c42ba804700524a343c9891d123e36ec34b873b24b2101427181028153013c05480b1171623b427b8029251a1e4c50580d7130649240b386f2816300a494688f317221e4c27b838d023602c45d680db131a49244bb83d4816313dc08d924f174d02a605880a9008e00a40b888c7125903f60238029251a1e4c2649243046203f492c820e81fb079c26485b10f261b6c0e6876b0e761ab2058c04f016203f418180471fed03f60238029251a1e4c07e8163003604ec9208047134e0e040ad89a082c713dc014928d0f2604ec92182310db60734319889282770cf448a40fd80524a343c985790ae204ec00d80fd02c6035c252909503d2289a0b1c04713360d040adc4e303d104ee2bc84f700524a3407e924304623fec36d40fd808e15e480d40b181620c0c023902e816303f492c80b109ee00a49468793027502c62b880b081fb13dc014928d0f2603f409dcbf50236248207ec4f7008e15d42b880b11b761a5c39d840509c603f45f9811b123d03f6014928d0f26040a058c4f717e2046c48e404f809e02c407e861d174e056c0b18173045e094c098813a82e704ec508827f09ee30ac82b905282c71e4c46c415b8f26236427b80df107e128450b413b89ee48fc38d413189ee1a9c689867b184605dc685910303ca0c4484d411f84a63c0a07ec0290162013c56f80291b29032606c8a948163013c04140a9808e0f0a047c0471805020e0238334809f013c04780a90105026e16b853b0a5e)))) (q (q (q (ReplayFast.packedGroup 6 0x13ac5ab80670f2602545e3411582061e4c08a8030820700a45698031005214dc29a8ae900de2bc2061c0f10052032420f80c3062e154c663867907ca316434e928d020313ac62f817d046214542e6925681ff068c0784097817e025a07ec02915a61e4c5af40f181e2038406f8505137d032e0ff8fa1011a0e8429780251a4d032606480cb01e31414073c39b13d5032e06480cb01ce141406f89e681cf14144f884f90a0a1b0428580e10545032e28280c90a063672064c5030a0213e406480cb01ce03841a640e78192140427c85030196039c0708a8a81cf032428084f90a06032c07384f92119039e014928d0192140427c85030196039c280862281cf0594064850109f2140c4e180cb80522e3456f8ba517562ea40b28a0c819313e401485030a0213ac06480cb179a30245fe8afd062e1e4c0be9247181602fc5b880eb17c614cc35286a70d3a3eea065c0c90a06032c06f8a20819700a428084f901964a3407383170f2605f460f8ea91499039e0148b030f263052065c0cb01be28fa065c0290196039c0be928c81cf154c33c8c59083e0c5c0148cf7251a094c0ce40cb8af200a427584d5161a02fc5c280eb17ee493c299892304761aba064c0c901960fa40d1817d1a6e05f407380e103ed039e86b85030c59032e27c80290192140c28084eb09aa032c073928d0f2605f418b84db017e048c0758be502ca289a075c31709d61354034814681cf140c5e540cb80520e941af80cb15d62f3c5e8817d261e31cc2c040cb80520e9418b80cb07e60fbc07386630cea4a3418b874d07123fac24b817d220e39a4689875f0ec203fc21340e7868e00a435a84cd0a662bcc7178c0c81970c5c1a380291a5619c433a867b099a485c2998b6115e624540328e9e8193030c27c8bfa818713e46aa40bf8a6a010205dc11f045502c6897855b043a066a056c19f1f8102ae236802d0b69029e69e8b3481371f6446f896f010b0b5c1cc407f8932018429e913d0e22071c0e4822d03fa1d1203dc42b1f0901e67028e9b050601a481d853d0a0244f40f7839110a9019e2bc80c924e1015e2b38558809f1e6c023877a808300c4020858700521422020c0310b0e00c401480a7005a199a018c0310dad00fe3ce80dd0f6900c60278057034600c401f804109ee1bcc7e74041808213dc35285d502020b54033839900c501de06e87ba80c71aec3dd404180ce0b541cc802900de13dc91f804105b2019c87782d5073213dc0d783a11eb2032c1b38c2f07ca0f7c21d84c10892341c00081d68083010406f80ac80831db42508814807f00c4020803f009e068c018805700c613dc3528c5905aa48fc2c6807900da30ec16a829f00ee03f203cc4f70d4a31642c6923f099a18e4014806f05aa3d6414f8367185e01e40e684a100f6039c4d7407985aa223c03bc0db0819018e014806f013613dc03c84cc807f00c401f804189ee1bcc817403f809e00c402b84f7007e0b647ac8367069500fe27b86a7184600a403781af05d2094c68581e5007e14ec29783a11eb23f6c233911506ce030c617912107ca3b341ef403f89ee1a9c6118029035e01bc17482531a16079403382d921de00fc66f852f07420ac201fc02900de0e8401f91151e7a093201fc53b0742140488a8ecb0ab100c60d1802900ae01bc02781af007e00c403b924d02ea0ab414882c90536018c9268253048e0b5403383990082005c64b4077806200a403785b280c713dc924802900de059a020c02900de0b54020865b01563c0c05f4041805201bc27b80410a761cf407540418cea198c27b802902f64a5c7fe8e6b07963fea018c02900de06bc018924d02ea46ec3d64031808201fc014806f09ee00c42058076806300a403788c50cea010403f80170baa018c014806f09ee057c0188077248608c436d81cb03be46741f280f11d3901fe031802900de0b541cc808500fe1b3c058407f834a02c2020c04100fe02a6926811d1caa4764008820c80ff00a40378077005201bc27b924304621b6c0e6815a80ef02a406e88bf0ae2230a020c02900de0b5416c81af00ce0e6404280410156032c05d404180ce021416a8399005201bc16c81af034a032c0aa403f809e068c02b8077008200fc03f802900de13dc081840b121e15e445788c3005201bc16a904f053e246a081c02900de0dd403f806305aa13dc29d829f0882040c7e5403f809e015c0d1803f00ed044e0bd86c281fb0b547ac829f06ce4c0c406403f80820b5461d803e81d70b5416c853b053e11044068579098500fe014806f007e03f203fc02900de05fc014806f02e5010627b925300fe1bd4075802900de010408980d901ba1b92089d2a51571010681792430462090436d812b0396044403187bb001e4b640488041008613ec55740eb80fe00a4037809a81cb03643dc409b8416026a03fd25300fd02a662588d680ff00a403791a705aa15c403f9093043501fe4d580d9156101de02781a300ae0b5403f80a901d603940b185750af20a7c03b8103121901de0e680ab0c7201dc33a866309ee0c5c98184a51fd643b417d82df06de0dc44548737092e03fc18d40e581d600a403780e481d713dc92982d5053e04ec45540a9815202ac97340bf853e223c2bc88988157199432786b8815301fc05580798dea494c033857b05aa13dc29d8f59053e) (ReplayFast.packedGroup 6 0x174c596401180260044068801501622cb2068c013002200542998b41016300a4355808a812710cc191408b80fa018402840158a62005405f81f90116001c0df90fd1ada060c047c1d30506070a045c0150a6202fc02dd18300b645748a4405b817e460c0fc81c9037a14147a38f0a80230054034805b00224b3405f4011802227bc00880dd14d5016e045805b0022029a045c05b002a01a4009853100ea3d348c181f901163a6425a839f037a0502045c069017e14148c181f91d3206f40588f432292097c308405b8a62005400880ef02321f64021c0691dca119c74d82831df2023c260839106c634241e083bf00b6043403c81050125004600a80690a6200a408a80630086004404581f51dca3be404784c106c634241e0810d00b5024e88f84a8811f01a477280d100ee1112045c0290086004419a40438a6200540348fdb00863a6c141849905120b3c772844508c209a4283407b9dca111403d85d704ba1722021c0431a1e023c5d340438a62005401480610b0e4a3403480430af63aec849864d0179010e00a80611d760b640148061002a018c00780130a6210d427492c90342010c78e8c891c6a449424f84b30aaa104c28b805b011603d419a404385b200a42748063001e336400a8069073e047419d804306f643640498489196d047616c802909d2018c00a843503424b24298800f00d2016c08e822b04e214b42a581c501e71e640798334823b08e419a40779df23714224805a80233f2403b8531002a01a42c3811f251a287c326801500d214c43d28a3d0022047203bc587096214c400a811f251a01dc034864d01ba00440348aaf023b076c03c8ee51df204740d6411f808e046e1f58a10822b045408cc0cb0029045600a81190236045444680130a66227208cc1190237004c0cc80130d55046603680151f420a24141841103c60b347c5411790d6018406c8050822b3e8414481ff24f502c60348f470161004e00992150029040e014806e802704540818029002a1f6400983af022d045608180150a623d3408c811b022a3d2208dd15d0205046600a8103000e04640c290fc8233005408181bf000e14c47a681150232070c0e98d6d059d04660fc8014822b0a1c1464103846a005405f824b020203644b74101851e08bc116826b055e3bbc1da811904cd03fe777822f076a1b2200ac01500520bf40378793085903f686e80fc81e303c406f91ae81e317144e840eb81b216ea00ac01501e21414043807301d604fc194810881d703ac3f38535103503ae078801501d603fc20b880e81ff1644075c531002a03fc03980271eaa03aa07fc0f1010e005207bc08700e503c600a85311a763c7c282802701e201d403982d71d223c9c6a982051876452c34093250926096c0c9818f1ab641e48a7829709d2182c2ee8ebf07da118c7c880e9210e3e4a078cd3b004e141473082030a3103ae6b68518819341440394015963a005406440e985b60f7a064c5371659005653580e1163a14d40748b35164a1f645a08015019103a607480e7163a03ac29a877081d73b14789841b01d63b14789844308360f942368587030245448498b390af6484a075c3e51b9a468a074c58701ba27a2064c46d00d615841f040c78c1649d2061ca6101c22c6205fcef300e502ee03a8ac2812f1f6c32080410fd902560be817b102d019e49d8047142d018603380db01e2018403380470e29020e26a85f7091a3e1a033c505166a020c030c0612412482c030c4f900ce37b4280850300ce03c407f879300c2025418b817d09b6018428080f101fe1e4c03390b70aea40da04acbcf0aea2f42030c0ff01e21404281806701920254030879309d6133c04b80c3017602fa061cbd10a662efa05fc6b70cee05f4275831724c60b7c28a8be507ca16a43248100817705f43288c732622317a04bc17d0f263ddc26683170d162efc22d9110812b02542808503019203c403380ff00c205f43c98097062e02ec05f84da81770c5c0be84eb16e602ec62f91cd0c9102ee3ac847f0af608c4061865b0175030e18b86630cea3fac20e874d1a1a0b7c24b83ad06e203a434d40978f26025c5e840958a0603c403380ff01d62f2a030cbcb02fa1e4c27584cf062e3ddc0308893017e14cc43880eb111501863c9806101d61052030c31702fa1e4c27584d516c2018474f843307ca1a0c33b86b7069214540808be50b521922033c0f100ce00a49444067812a019c07880c90a0213e43c980c3018e305c05f8b7a818f133c06d8793018e25fc0ba924d048e46ec2cc40c78f2602fc4dd924d079a094c6398f02818703c404a80670a0213e427584d501860cac0638065213a1e4c07088d5249e2b02063c4330799030e078809500ce140427c80eb0655025603380f100520324281850109f213ac26a8aef17aa1e4c5ee80bf16ba02545e280db01ee265a04ac02915de1e4c1ce8bdd017e2d7429986af018e10cc030888680cf03c401482350a0603c401480c309f2032404a8067251a140c27c909d1aae15dc9268253076214cc070833680cf13ac06d8029132625644cc898f0a66019a04ac4f90a06032407880c3012a088c014928d0a0613e46ab80f7a4e601a426a84330cee140427c84cf0c3643b411881cb038e44bc2a88f1d06ce0b841f292570b3e09f435191eb01ed0256081811501fa)) (q (ReplayFast.packedGroup 6 0x115c016803101fa014c5b540fd89ee01ba079c17b09ee138c20280051b76106c6af806f16f903c620284e301de1a0c1f084570d1a00a416883df083635ec7de8b070622086c2ae8af906ce014a077c0ef0e76001407980f122f61fb2079c005005204d456e40f198e6194408940ef81de138c202802d07be0f8424d90c1087610141ef84e3088e1674120914481df1cec01682c3006200a420283df083603bc3f68b7d086e2b72077c4e3090d03168428e2b018901060168b2a800b00140204031800a00c2076c00523e100e6002803881d700141b240e1800a16da06fc0050525036e00286e881af00140d440d3800a47ea068c00523f903360028c42818f00146f540c3800a19ba060c005247d02f60028e208177001461440b7800a30b2058c0050bd502be0028d30815b00146224091800a30ba03fc0050d5d016600286a480a700141a7400f800a0d42005c005060d002661d800b001e002489882d7015a003c01489ef01be0d52007c00505ae002400582d509ae0144058804100a6003c02c80c1015e12ac29084d903d60ecc116405985aa135c028805901ba0b5c169923280b30b5426b805100b2037400284f7002a0b5c16a80e11172289c1c686cd00fe46aa02cc0dd000a010416b8058801f001402980b100820b5426b805105ae003c290405981c227f2007c22f1ed608ac004800b09b2003c14482cf019a07448238091038a03b4727405380a608e416b833480a70b2416682c501620b5426b805105ae0024169800b09b2003c115822d04a60974137826d016e014c02c928d002a0c4423a8291017607140f280bd018e436c32e83d30185031e37386df028a1b8a061c00509ee318205ec00505a6005416b82d501ba03c445c88251436289c22f84f704ed02ee16b80f2816f02dc137826d077502de156800f0e0e0b3c14c81b481630b5426b805105ae02b429140af8012002c15a82b7015d02b626984d7027e01d2030c4ff09c205641978217029d00be11e8245005e416c030822e80234574008822b1aee04241308f628157001426640a7800a1a9a017c189005d023e2a18042810710146dd86970662165c124908680fb137413a406f9b7605ac20d806f04620524324867b1ae6210a037d1e1045901ae039815709ca091478c822d19b6190c2ce4061857a0acc0c1902a80b70a2c1428182805f457494f82651ffe40ac88e822f057a1bc482d4013802601cc184932522ba38a41e38055205d004e00a88de8023061c87340058022004c2988005007a00bc53540459e9a1d5c8ae8f36807b00f405f402f8a62001401780bf002600f6034805a805f148c008c011098e001400980690a62068c96d80610d3e00bc0bd8045151209cc8bd816b007a2ae45578ab723ba192474440458026001400884c700d214c40d192db00c21a7c08d80d9007b011c0308005098e004400980690a62068c96d863102f600cc046917b008a22b44d4803d10650186017802d152e00bc0168602805f004c0178587179600bc35e8012808b02347ed849906f2006c069830c805f011402391ab005d011601780050026004426380690a62068c96d869f247100be00884c700260014034853103464b6c34f8aa701b6252c0238a88800b004c002802900de0bf2002c061008a004401780050a6a004c5a08b25063201ac59a8181060a2cfa035c0451a79018602280050a6a004c0308b410f6225bc90180a680c30014009802900de011c0758262808b3f2417e8013010e01cc29885050f7e3a442368563015500be0098587017a00140098587039e040c20b8b2a800b004c2c38005005e03f458a402f805e004c0228061208a17d2030c045000a00bc27c80130a62040c6c08b12808b004418c8005005e13e400982d50a6236a40228b1d16fe00a4300817b0dea105489c8d24808b004418c80050026040c0228181060a2c7a022c1030185001601780130a62021c0028072805f0bf4009802f00c2040c934804500e62c72022c4cf008a01ac23683e107c648741d781950b82020a017c013005e01f4022928d075e0604055407d805e004c0818011006602ec71480c31946088402ad15d1d5a00746558243195a02da017c013020600bc4f280c700aa037c58c4055830211b41ec402f8286062c02a4013815a023c06b801300ea02c403e4013802602b4298808f005e3fcc0158d5301a21414793826d1ac63ee206bc0ad011e00bc7f98d531e4e09b40158505002614c406b8d6301a23ee206bc537015a023c03a861f00f9023e056808f01ae14dc58e40d7811e2cb2068c2031c2e35b2017c09d00e6015406880d7015a141400980110a6204f48ae83931c52328c00280ef0a320b3c2ef8009005e07c4641821109ce4b9c85290a1063a45347b185cf0e661cbc30c81b3076e108a06bc0d1015a027403980130a6e21d409e915d1c52328c5008f630c32035c21140d1815a034495b80d1153d03be056825716d103460568505013a01cc00985311946001428c8009005e320c10884e70bc2034429b838d06da18545bb40d1815a02c606e861713f502b605682ab002502b605f80ad011e029a056c01300fa0b5c05f808f051e02b406c896f055e03fa047c013002b00a411a4013802a02c400940159a7614c405f805b1a7607e42828531017e3d3400381bf209a35b404782ce8027) (ReplayFast.packedGroup 6 0xfec94a92d6802f002401480cb02be00b40218016808b395422480ec807f002401485b9011500ce016803f001200a4019403f8012040c2a180691dca3a6c141803f01423d3c3d6403f807a02842a180690012040c018802d00f2011409280150096010c01f404b9d360a24141849901e2025c1674045805a108454c403d8346002200ac015001100ce1ee808a806300c41a38009005213dc0168603011500c6019800909ee00b40188079065900c6018800909ee13d436840338062002427b804a8063037400484f7005a2a5a012c0dd1491008e01480ce8037024c00440178046192a00ac0590e12029a006c4b509820572004c00d00120c3c1308289045d003605f80099a7a039c0168b2b001a002471c400d802a00cc01e8017165a00c4022801b07c20f8c00683970752433a006c3e107fe07fc20880fb1f420a6403280130a7a0b5c012860b1eba003405980211a2d00966a885f6803736240ff84111f42115c2f9846900a2106c0298387004a006c044874080a703bc17f401b83fe10447d080650ab6009410e801b018901462f983df01d2101c8098095072e0092022c03d00262cf45a0857100fe19440558663002e2cb400a80310822072c7d0827f03fe00cc8bd8b39063a3564057841b07c6115c05880770c0a3ad4012c55b1d963b7c05a4015807a005c5968025002a00c6009803116790056022802511be002429e803d002e2cb44b380e1167a01445a08015164e44f47d5828f03da0a9c0e14051804a237c01e8017165a0024022896701c2069c59e40458012038c0228b3d0026391a022c017165a00f40048025040200c646f8031034e2d02012c00905ae00947c687d7031a1e5a012c0650012005c01287d7008a1e0494c8324808b002401287d700262cf43e18411039600f4657917f18b22d042b88058804b002403285c305ae0e647234009807a0094005800900a2237c029857104f22cf2012c05111be019400480e30135002602888df1f42104414c81ff0a7a00f416b8017165a009427c8345167a011403a80850f023e34004805710560e1c05d408580fe19440e583f5195e021404840758a7a13e41a2807516790116012853d09f20d1459e805111be00f402280758ae2014e8bf8b40808b030c4b74025807a0094005805111be011401e8025015619d400b8b2d06160c5c79a883c804b01d41c3830b00a2237c20881cb002e2cb418b8025064606c432884571ab2021468686730d12014a012c017165a014446f82d7062e02340228fa108220a640ff80650ece3e3461c80251a2e02ca046c1970199021600b8b2d15fe01de0ea8aca80eb005c59680df0615014601e8017165a06440708b3d01a615c40808b40808b00243ec403d89d6005c01e82d704ea13842918050807b13bc45d4017802e00f40c840438a86032c021401f80d2150c77284450a8606ac25d80691dc20fec03a8ebb057e0f7c85f80d4802f023403b804500d2005c00f803d1dc22d0401685430152021459e408d808a00f4016807901b603744f4803d09e62cfa042c57101562c94595869f0fb101de00b804500d20214047401781e601140348017011a02142a180fd07fa03d407c82a101fe07147618077012e1bb207fc0fd008a161403b40fd81e20112079c045011a041c078c06903ea0dec1b140ed805a3b947f791d8811b0234022803d02d21442022c045007a039a03ac3fb0b3a111c1ef40459a7a0f24022807481b729bc279858714c9007e00f8dbd1902149420384671cb211241bb8e9506c101860c480608193101c1f640bd805641b201ec53b007902be27780ec812f12ec13440958036043a041c16d005501be2a1862e809b1c7c37c8702805700ac03940318f62004c46f838d068e2cf40168031080e14948d28c8107be063493584cf08ae106c1258015001e02bc34384ef0c762cec19981e51cf227b2018c013167a237c00a897105ae36244b684ef1f8211342b1841b08ae02ba00ac4f301b5004e0268405002a0f7c27180310482004c2f3914521820b442cb85bd1d71013600a840507c20f7c24d873b0026179c0168e1d108611cc32a915a806310141f084e30b3e17a41164015802a10141f083df0026179c88d802d253e151494d4015880a0f841ef849b0c6a138c01682d1002a10ec25d84c11b8a0bac10d8644802b013439d84e30a5617440414013880a00b4009801500621a5c1ef804d01924a6a018c013045236f400a8ccb09c6101488d869707be01341ab846706b201cc03782ea802b005418083a30027005420283010062004c18882f100e60642009c0310c6e025c01880950062004c0788367060200b405e896881e300c40098637080a00b46dd8697193a106c22b8073165a2cac1c682f901df311c00740bd817a0e34343867b1dce0be204bcb2d012b01340394031a4b21014665911b0d2e0f7c6cc8469006233fc037c70d057500c62718ccb24d210141758d9911ba446c34b872308d20aea00ac01500520c040168031133221ac01680310452150c0028b5e8063025403780950062057c2028d9b22f6025a04ac4e3080a08a4077868307c20d5c6dd925105d501be078803109ee057c39d809500de025a078c03100521cec3e9403181e203cc0bd840507be0f8420d80ef0d063ef4188855d06ce00c41ab8228806303bc346840507c2))) (q (q (ReplayFast.packedGroup 5 0xc406e879d00161e6a010c09f009a00d401d80370dfa029437b4019836e139c885801900450006282802f1e4e08bc1158f6b24de01cc0038001004e385411b82430de200cc1638ca3040604ac0b78151029a149c6b781b7004200fe25e84b508e60f62019cf2700e614140c19029059d009605a80b900be4072011c021096a394c1ec402189ce008488583ff00660e0c728401f801229e40028a6a801700fc00285230016008c2dc400b803e1684005840f0049008e01f849d01ba03640758040803f008c01788b6801700241e485e700160d1c1b6845f003e13dc06c80050eb602b415c920d07ca10fc18983e107be106c24d805308e60e2c23c83f70d261d743364041926a2784858921c803f002c1b682150d0a310468680dd08be0d1c2f380ad05720f9418c83df07c2007c24e87a513c227bc7aa8a3c803f00b400f802f2535002e0058023804600fe004861e8017037401f8a2b005e179c0e08009140200bc02082810015010625b852709c203da005c06d001602dc07b81cb0f4a0424745403f8bce01ac04380148037006c76d403d9cc601ca017d29f04ca3ffc017802a806700b41a1403181ba1d8a014c4510171005600a803d006200a40198190807b139416b805d0812093c66b8ed71d223f0492b827b1db100ce6a99051087100c600a84e5006600c400a8029008100c600a84e5005200c40198b2c80630054272803100670c240354031802a00a446f819109ca01741d380e08047037400289ee803f00243c3401b805a4a6c1e24017894e04ca00ac2790222022a009c02b0a0a3c9c6a982050fca098410984ab009202f2004c009005200541a3801b002e004c13c868f0115005e0048015068e00a408b801f002e00240118047126d008e00d801f002e284a00dc009003600541a3802910d5006e004801b007a494c00f8017148a005c16b827900fa24ca00fc015001200a41a3808b007a006c00b803105ae007c01180c101a63f3c03280d9009e170c1cc892a804715c400f8015001200a41a3808b002e00f43c980d900cd007e0048017007a1e4c00f85711491007e004801b007a005401483470116005c01880c101a603647e787a500ca005401880c705ae0e640b8401b8dba005e0048015068e008a00ac00900524a3401f854300d2005c01885070096010c00a8062802f00fc2a1806900363b94233807904e606ac00b8fdb00f610d200dc03f00d2150c004803300620144037801b00ae00fc0348543008a0a7400f804301ca1e2202bc03f0012040c4624051807e0024081805100e2011c0974051807e01a42a18013008a005c00fce9b05123f6c0788499003e) (ReplayFast.packedGroup 4 0x2f475f80c90145002e16b85051906001c0398d5302ee03dc00a808b005600bc2748dad1c12124c1c38231002a065422b82a90292193c345800f06d1001e000825b04c200bc003822d1ea200740058fcf010e354c00a805b036d002e282809d00160e4c035400b805a001c008800104c2096c116801d1ea200bc00681951e8a006424982cf036e0a64293808309c241bc7cd8023070e0d6c01080dd03820cb400580d7141d008e000826104b6001c116801d005e3d440ca8f450032124c0db852709c2008a00ec01100aa007428e4023800e000412d8261045a3d44017802d0022050c0ca8f450032124c0db8527065a00b40188027211d0066003822d000209842828009059607c46b28291010614e498f400780020984282825b005e00b411e824504860f1c167806103e235940a780070032105c293853b09ce3b9400684671e7a3cec2ab838706a640f4011832d006601c454380d70f6500ce016832d0062009e6bc8026806313cc2e54027825e0342011c02d00421a3c196800b801617b40408038804300b4018832d0016166a00cc5050002098412d823d059e07c40a7802f0a9a354c7e78d65048a018401683c7048604ac08585ff044e005c16b8019190614e42738153255217ec006914d0756118c64d855901323b2c02680212556)) (q (ReplayFast.packedGroup 2 0x6c05a821f007e009425787310ab63b3488486108007001c03982051aa600ac00082610a0a005c12d802f05ae320c00586810c4a15ac77784fd005221040968003257e03d2005c53905ae1414641800700e6081407b80150002096c017914f0016137c01e80130772000c30583d908c6473c11682510596) (ReplayFast.packedGroup 1 0x1f92000400480030c3e007a001c005116a00060008261005e005c00380f700e600ac6a982050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26914 : (runProg 6 (evenMask 217) (s26914,get4 s26914 0) p26914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h54 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s26914 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z6853,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1191,(R (R (R Z7338 u54 54) u75 75) u118 118),Z1191,Z1191⟩,⟨Z2168,Z7822,Z2168,Z2168⟩,(R Z3208 u118 118)⟩,⟨⟨Z277,Z7000,Z277,Z277⟩,⟨Z1486,(R Z7444 u77 77),Z1486,Z1486⟩,(R u48 Z2361 48),Z3649⟩,⟨⟨Z565,Z7142,Z565,Z565⟩,⟨Z1796,(R (R Z7552 u54 54) u118 118),Z1796,Z1796⟩,(R u119 (R u113 Z2612 113) 119),Z4816⟩,⟨⟨Z1005,Z7237,Z1005,Z1005⟩,⟨(R Z1971 u118 118),(R (R Z7680 u54 54) u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2956,Z6751⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1245 96),(R Z7367 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2204,Z3320⟩,⟨⟨Z309,Z7035,Z309,Z309⟩,⟨(R u96 Z1557 96),(R Z7465 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2431 112),Z3762⟩,⟨⟨Z694,(R (R Z7166 u54 54) u118 118),Z694,Z694⟩,⟨Z1845,Z7577,Z1845,Z1845⟩,Z2672,Z5260⟩,⟨⟨Z1035,Z7271,Z1035,Z1035⟩,⟨(R u119 Z2019 119),Z7746,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2999,(R Z6772 u75 75)⟩⟩,⟨⟨⟨Z173,(R Z6923 u75 75),Z173,Z173⟩,⟨(R u89 Z1340 89),(R Z7386 u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u48 Z2261 48),Z3395⟩,⟨⟨Z380,(R Z7066 u75 75),Z380,Z380⟩,⟨(R u32 Z1642 32),(R Z7488 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2481 112),Z3847⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7190 u77 77),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1868,(R (R Z7626 u54 54) u118 118),Z1868,Z1868⟩,(R u113 Z2725 113),(R (R (R Z6274 u54 54) u75 75) u118 118)⟩,⟨⟨Z1088,(R (R Z7295 u75 75) u77 77),Z1088,Z1088⟩,⟨(R u112 Z2071 112),Z7770,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3042,(R Z6792 u77 77)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6946,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u89 Z1397 89),(R Z7411 u77 77),(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2326,Z3519⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z7108,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7525,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u113 Z2552 113),Z4348⟩,⟨⟨Z941,Z7213,Z941,Z941⟩,⟨Z1920,Z7660,Z1920,Z1920⟩,Z2840,Z6647⟩,⟨⟨(R Z1146 u118 118),(R (R (R Z7315 u54 54) u75 75) u118 118),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z7798 u54 54) u118 118),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3101,Z6821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1195,(R Z7353 u75 75),Z1195,Z1195⟩,⟨Z2172,Z7830,Z2172,Z2172⟩,(R u119 Z3248 119)⟩,⟨⟨Z287,Z7008,Z287,Z287⟩,⟨(R u89 Z1503 89),(R (R (R Z7448 u54 54) u77 77) u118 118),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2378 112),Z3665⟩,⟨⟨(R Z612 u75 75),Z7150,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1813,(R (R Z7558 u54 54) u118 118),Z1813,Z1813⟩,(R u113 Z2616 113),Z4929⟩,⟨⟨Z1019,Z7254,Z1019,Z1019⟩,⟨Z1978,Z7687,Z1978,Z1978⟩,(R Z2970 u50 50),Z6758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6902 u77 77),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z7371 u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,Z2217,Z3335⟩,⟨⟨Z329,Z7046,Z329,Z329⟩,⟨(R u96 Z1561 96),(R Z7471 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2435 112),Z3769⟩,⟨⟨(R Z719 u77 77),(R Z7176 u75 75),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1850,Z7596,Z1850,Z1850⟩,Z2677,Z5380⟩,⟨⟨Z1039,(R (R Z7278 u54 54) u118 118),Z1039,Z1039⟩,⟨(R u119 Z2023 119),Z7751,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3009,(R Z6777 u75 75)⟩⟩,⟨⟨⟨Z179,(R (R (R Z6927 u54 54) u75 75) u118 118),Z179,Z179⟩,⟨Z1347,(R (R (R Z7391 u54 54) u75 75) u118 118),Z1347,Z1347⟩,(R u112 Z2275 112),Z3489⟩,⟨⟨Z386,(R Z7072 u77 77),Z386,Z386⟩,⟨(R u96 Z1648 96),Z7495,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2496 49),Z3854⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7196 u77 77),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1874,Z7646,Z1874,Z1874⟩,(R u119 Z2817 119),(R Z6303 u77 77)⟩,⟨⟨(R Z1094 u81 81),(R (R Z7301 u75 75) u77 77),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2083,Z7776,Z2083,Z2083⟩,(R Z3049 u121 121),Z6797⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6961,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1420 32),(R Z7417 u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2333,Z3568⟩,⟨⟨(R u9 Z469 9),(R (R Z7113 u54 54) u118 118),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1756,Z7531,Z1756,Z1756⟩,(R Z2574 u118 118),Z4532⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z7218,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1925,Z7665,Z1925,Z1925⟩,(R u119 Z2876 119),Z6721⟩,⟨⟨Z1175,(R Z7323 u75 75),Z1175,Z1175⟩,⟨Z2144,(R (R Z7803 u54 54) u118 118),Z2144,Z2144⟩,Z3107,Z6826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1229 96),(R (R (R Z7357 u54 54) u75 75) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2182,(R (R Z7835 u54 54) u118 118),Z2182,Z2182⟩,Z3260⟩,⟨⟨Z294,(R (R Z7017 u54 54) u118 118),Z294,Z294⟩,⟨(R Z1516 u77 77),(R Z7453 u77 77),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u112 Z2388 112),Z3704⟩,⟨⟨(R u9 Z619 9),Z7155,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1818,Z7566,Z1818,Z1818⟩,(R Z2650 u50 50),Z4971⟩,⟨⟨Z1024,Z7258,Z1024,Z1024⟩,⟨(R u119 Z2006 119),(R (R Z7736 u54 54) u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2988,Z6763⟩⟩,⟨⟨⟨(R Z139 u75 75),Z6911,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1307,(R Z7376 u75 75),Z1307,Z1307⟩,Z2229,Z3357⟩,⟨⟨Z348,(R (R Z7053 u75 75) u77 77),Z348,Z348⟩,⟨(R u96 Z1601 96),(R Z7476 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2472 112),Z3793⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z7181 u75 75),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1856,Z7611,Z1856,Z1856⟩,Z2681,Z5543⟩,⟨⟨Z1044,(R (R Z7284 u54 54) u118 118),Z1044,Z1044⟩,⟨(R u48 Z2047 48),Z7757,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3020,(R Z6781 u77 77)⟩⟩,⟨⟨⟨Z186,(R Z6933 u77 77),Z186,Z186⟩,⟨Z1359,(R Z7398 u77 77),Z1359,Z1359⟩,(R u112 Z2285 112),Z3496⟩,⟨⟨Z403,(R (R (R Z7077 u54 54) u77 77) u118 118),Z403,Z403⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7502,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2507 113),Z3866⟩,⟨⟨Z924,(R Z7201 u77 77),Z924,Z924⟩,⟨(R (R Z1897 u5 5) u33 33),Z7651,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u119 Z2832 119),(R Z6339 u77 77)⟩,⟨⟨Z1124,(R (R Z7306 u75 75) u77 77),Z1124,Z1124⟩,⟨(R u9 Z2093 9),Z7781,(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3080,Z6804⟩⟩,⟨⟨⟨Z262,Z6975,Z262,Z262⟩,⟨(R u96 Z1446 96),(R Z7424 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2344 u77 77),Z3633⟩,⟨⟨Z504,Z7131,Z504,Z504⟩,⟨Z1762,Z7538,Z1762,Z1762⟩,(R u49 Z2579 49),Z4743⟩,⟨⟨(R Z985 u81 81),Z7225,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1942,Z7670,Z1942,Z1942⟩,(R u49 Z2898 49),(R Z6733 u77 77)⟩,⟨⟨(R u119 Z1181 119),(R Z7329 u75 75),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2151,(R (R Z7809 u54 54) u118 118),Z2151,Z2151⟩,Z3146,Z6841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z6875 u54 54) u118 118),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1238 96),(R Z7362 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2188,(R (R Z7846 u54 54) u118 118),Z2188,Z2188⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z298,Z7026,Z298,Z298⟩,⟨(R u96 Z1547 96),(R Z7458 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2409 48),Z3756⟩,⟨⟨(R u9 Z631 9),Z7160,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1822,Z7571,Z1822,Z1822⟩,Z2667,Z5140⟩,⟨⟨Z1029,Z7264,Z1029,Z1029⟩,⟨Z2014,Z7741,Z2014,Z2014⟩,(R Z2994 u121 121),(R Z6767 u75 75)⟩⟩,⟨⟨⟨Z160,(R (R Z6917 u75 75) u77 77),Z160,Z160⟩,⟨(R u89 Z1336 89),(R Z7381 u75 75),(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R Z2239 u75 75),Z3378⟩,⟨⟨Z352,(R Z7061 u75 75),Z352,Z352⟩,⟨(R u96 Z1605 96),(R (R (R Z7481 u54 54) u77 77) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2476 112),Z3823⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7186 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1863,(R (R Z7618 u54 54) u118 118),Z1863,Z1863⟩,(R u119 (R u113 Z2718 113) 119),(R Z6173 u77 77)⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z7291,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u112 Z2064 112),Z7766,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3031,(R Z6787 u77 77)⟩⟩,⟨⟨⟨Z191,(R Z6940 u77 77),Z191,Z191⟩,⟨Z1380,(R Z7405 u77 77),Z1380,Z1380⟩,Z2312,Z3503⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z7083,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1712,(R (R Z7507 u54 54) u118 118),Z1712,Z1712⟩,(R u113 Z2516 113),Z3875⟩,⟨⟨(R Z932 u81 81),Z7206,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1911,(R (R Z7655 u54 54) u118 118),Z1911,Z1911⟩,(R u119 Z2836 119),Z6467⟩,⟨⟨Z1138,(R Z7311 u75 75),Z1138,Z1138⟩,⟨(R Z2104 u33 33),(R (R Z7789 u54 54) u118 118),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3092,(R (R Z6813 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6995,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1456 96),(R (R (R Z7429 u54 54) u77 77) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2348,Z3642⟩,⟨⟨(R Z509 u73 73),Z7136,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R (R Z1787 u3 3) u33 33),Z7545,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u119 (R u113 Z2602 113) 119),Z4774⟩,⟨⟨Z990,Z7232,Z990,Z990⟩,⟨Z1957,Z7675,Z1957,Z1957⟩,(R u49 Z2910 49),Z6746⟩,⟨⟨(R u119 Z1187 119),(R Z7334 u75 75),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2164,Z7817,Z2164,Z2164⟩,(R Z3153 u121 121),Z6847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u119 Z1192 119),(R Z7340 u75 75),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2169,(R (R Z7824 u54 54) u118 118),Z2169,Z2169⟩,(R Z3210 u118 118)⟩,⟨⟨Z282,(R (R Z7004 u54 54) u118 118),Z282,Z282⟩,⟨(R u89 Z1497 89),(R Z7445 u77 77),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2375 112),Z3651⟩,⟨⟨Z567,Z7143,Z567,Z567⟩,⟨Z1799,Z7554,Z1799,Z1799⟩,(R u119 (R u113 Z2613 113) 119),Z4860⟩,⟨⟨Z1016,Z7249,Z1016,Z1016⟩,⟨(R Z1974 u118 118),(R (R Z7681 u54 54) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2959,Z6752⟩⟩,⟨⟨⟨Z87,Z6889,Z87,Z87⟩,⟨(R u96 Z1247 96),(R Z7368 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2205,Z3322⟩,⟨⟨Z310,Z7036,Z310,Z310⟩,⟨(R u96 Z1558 96),(R Z7466 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2432 112),Z3763⟩,⟨⟨Z714,Z7170,Z714,Z714⟩,⟨Z1846,Z7591,Z1846,Z1846⟩,Z2673,Z5269⟩,⟨⟨Z1036,(R (R Z7273 u54 54) u118 118),Z1036,Z1036⟩,⟨(R u119 Z2020 119),Z7747,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3002,(R Z6773 u75 75)⟩⟩,⟨⟨⟨Z174,(R Z6924 u75 75),Z174,Z174⟩,⟨(R u89 Z1341 89),(R Z7387 u75 75),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R u112 Z2269 112),Z3397⟩,⟨⟨Z382,(R Z7067 u75 75),Z382,Z382⟩,⟨(R u96 Z1643 96),Z7489,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2485 112),Z3849⟩,⟨⟨Z883,(R Z7192 u77 77),Z883,Z883⟩,⟨Z1869,Z7643,Z1869,Z1869⟩,(R u113 Z2726 113),(R (R (R Z6275 u54 54) u75 75) u118 118)⟩,⟨⟨(R Z1090 u81 81),(R (R Z7297 u75 75) u77 77),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u112 Z2073 112),(R (R Z7771 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3044,Z6793⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6947,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1399 89),(R Z7413 u77 77),(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2327,Z3521⟩,⟨⟨Z459,Z7109,Z459,Z459⟩,⟨Z1749,(R (R Z7526 u54 54) u118 118),Z1749,Z1749⟩,(R u113 Z2556 113),Z4352⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z7214,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1922,Z7661,Z1922,Z1922⟩,(R (R Z2864 u54 54) u55 55),(R Z6715 u75 75)⟩,⟨⟨(R Z1147 u118 118),(R Z7318 u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7800,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3103,Z6822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1203 32),(R Z7354 u75 75),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2177,Z7831,Z2177,Z2177⟩,(R u119 Z3251 119)⟩,⟨⟨Z288,Z7009,Z288,Z288⟩,⟨(R u89 Z1505 89),(R Z7450 u77 77),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2385 112),Z3668⟩,⟨⟨(R Z613 u75 75),Z7151,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨Z1814,(R (R Z7560 u54 54) u118 118),Z1814,Z1814⟩,(R u113 Z2617 113),Z4938⟩,⟨⟨Z1021,Z7255,Z1021,Z1021⟩,⟨Z1988,Z7733,Z1988,Z1988⟩,Z2985,(R (R Z6759 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6904,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R (R Z7372 u54 54) u75 75) u118 118),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2218,Z3337⟩,⟨⟨Z330,Z7047,Z330,Z330⟩,⟨(R u32 Z1579 32),(R Z7472 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2436 112),Z3771⟩,⟨⟨(R Z720 u77 77),(R Z7178 u75 75),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1851,(R (R Z7600 u54 54) u118 118),Z1851,Z1851⟩,Z2678,Z5403⟩,⟨⟨Z1040,Z7280,Z1040,Z1040⟩,⟨Z2025,Z7752,Z2025,Z2025⟩,Z3011,(R Z6778 u75 75)⟩⟩,⟨⟨⟨Z180,(R Z6929 u75 75),Z180,Z180⟩,⟨Z1349,(R Z7395 u75 75),Z1349,Z1349⟩,(R u112 Z2279 112),Z3491⟩,⟨⟨Z389,(R Z7073 u77 77),Z389,Z389⟩,⟨(R u96 Z1649 96),(R (R Z7496 u54 54) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u49 Z2499 49),Z3855⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z7197 u54 54) u77 77) u118 118),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7647 u54 54) u118 118),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u119 Z2823 119),(R (R (R Z6330 u54 54) u77 77) u118 118)⟩,⟨⟨Z1095,(R (R (R (R Z7302 u54 54) u75 75) u77 77) u118 118),Z1095,Z1095⟩,⟨Z2086,(R (R Z7777 u54 54) u118 118),Z2086,Z2086⟩,(R Z3051 u121 121),Z6800⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z6966 u54 54) u118 118),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u96 Z1440 96),(R (R (R Z7418 u54 54) u77 77) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2335,Z3613⟩,⟨⟨Z475,Z7117,Z475,Z475⟩,⟨Z1759,Z7532,Z1759,Z1759⟩,Z2575,Z4680⟩,⟨⟨Z967,Z7220,Z967,Z967⟩,⟨Z1929,Z7666,Z1929,Z1929⟩,Z2885,Z6722⟩,⟨⟨Z1177,(R Z7325 u75 75),Z1177,Z1177⟩,⟨Z2145,Z7805,Z2145,Z2145⟩,Z3131,Z6827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6867,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1232 96),(R Z7359 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2183,(R (R Z7836 u54 54) u118 118),Z2183,Z2183⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z295,Z7021,Z295,Z295⟩,⟨(R u32 Z1530 32),(R Z7454 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2389 112),Z3708⟩,⟨⟨(R u9 Z624 9),Z7156,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1819,Z7568,Z1819,Z1819⟩,(R Z2651 u50 50),Z5062⟩,⟨⟨Z1025,Z7259,Z1025,Z1025⟩,⟨(R u119 Z2009 119),Z7738,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2989,(R (R Z6764 u75 75) u77 77)⟩⟩,⟨⟨⟨Z141,(R (R Z6912 u54 54) u118 118),Z141,Z141⟩,⟨Z1327,(R Z7377 u75 75),Z1327,Z1327⟩,Z2232,Z3359⟩,⟨⟨Z349,(R Z7056 u75 75),Z349,Z349⟩,⟨(R u96 Z1602 96),(R Z7477 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2473 112),Z3794⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z7182 u75 75),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1857,Z7612,Z1857,Z1857⟩,(R u49 Z2698 49),Z5548⟩,⟨⟨Z1046,(R (R Z7285 u54 54) u118 118),Z1046,Z1046⟩,⟨(R u48 Z2050 48),Z7758,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3021,(R Z6783 u77 77)⟩⟩,⟨⟨⟨Z188,(R Z6936 u77 77),Z188,Z188⟩,⟨Z1360,(R Z7401 u77 77),Z1360,Z1360⟩,(R u112 Z2286 112),Z3498⟩,⟨⟨Z404,(R Z7079 u77 77),Z404,Z404⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7503,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2509 113),Z3868⟩,⟨⟨Z927,Z7202,Z927,Z927⟩,⟨Z1899,Z7652,Z1899,Z1899⟩,(R u119 Z2833 119),(R Z6345 u77 77)⟩,⟨⟨Z1126,(R Z7307 u75 75),Z1126,Z1126⟩,⟨Z2095,(R (R Z7782 u54 54) u118 118),Z2095,Z2095⟩,Z3086,Z6805⟩⟩,⟨⟨⟨Z263,Z6976,Z263,Z263⟩,⟨(R u96 Z1450 96),(R Z7425 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2345 u77 77),Z3635⟩,⟨⟨(R Z506 u73 73),(R (R Z7132 u54 54) u118 118),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1763,Z7539,Z1763,Z1763⟩,(R u49 Z2589 49),Z4753⟩,⟨⟨(R Z986 u81 81),Z7226,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1951,Z7671,Z1951,Z1951⟩,(R u49 Z2901 49),Z6739⟩,⟨⟨(R u119 Z1184 119),(R Z7330 u75 75),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2153,(R (R Z7810 u54 54) u118 118),Z2153,Z2153⟩,Z3147,Z6842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z6877 u54 54) u118 118),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1241 96),(R Z7363 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2189,(R (R Z7847 u54 54) u118 118),Z2189,Z2189⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z299,(R (R Z7028 u54 54) u118 118),Z299,Z299⟩,⟨(R u96 Z1548 96),(R Z7459 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2428 112),Z3759⟩,⟨⟨(R u9 Z637 9),Z7162,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1827,Z7572,Z1827,Z1827⟩,Z2668,Z5158⟩,⟨⟨Z1030,Z7265,Z1030,Z1030⟩,⟨(R u119 Z2015 119),Z7742,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z2995 u121 121),(R Z6769 u75 75)⟩⟩,⟨⟨⟨Z161,(R Z6918 u75 75),Z161,Z161⟩,⟨(R u89 Z1337 89),(R Z7382 u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R Z2240 u75 75),Z3384⟩,⟨⟨Z354,(R Z7062 u75 75),Z354,Z354⟩,⟨(R u96 Z1606 96),(R (R (R Z7482 u54 54) u77 77) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2477 112),Z3829⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7187 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1864,Z7621,Z1864,Z1864⟩,(R u119 (R u113 Z2719 113) 119),(R Z6175 u77 77)⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z7292,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u112 Z2065 112),Z7767,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3032,(R (R (R Z6788 u54 54) u77 77) u118 118)⟩⟩,⟨⟨⟨Z192,(R (R (R Z6941 u54 54) u77 77) u118 118),Z192,Z192⟩,⟨(R u89 Z1388 89),(R (R (R Z7406 u54 54) u77 77) u118 118),(R u89 Z1388 89),(R u89 Z1388 89)⟩,Z2313,Z3505⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z7089,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1723,Z7510,Z1723,Z1723⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z3885⟩,⟨⟨(R Z933 u81 81),Z7209,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1912,Z7657,Z1912,Z1912⟩,(R u119 Z2837 119),(R (R Z6473 u54 54) u118 118)⟩,⟨⟨(R Z1143 u118 118),(R Z7312 u75 75),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2110,(R (R Z7790 u54 54) u118 118),Z2110,Z2110⟩,Z3093,Z6817⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6996 u54 54) u118 118),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1457 96),(R Z7431 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2352 48),Z3644⟩,⟨⟨(R Z510 u73 73),Z7137,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R Z7547 u54 54) u118 118),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R u113 Z2603 113),Z4785⟩,⟨⟨Z992,(R (R Z7233 u54 54) u118 118),Z992,Z992⟩,⟨Z1959,Z7676,Z1959,Z1959⟩,Z2946,(R Z6748 u75 75)⟩,⟨⟨Z1188,(R Z7335 u75 75),Z1188,Z1188⟩,⟨Z2165,(R (R Z7818 u54 54) u118 118),Z2165,Z2165⟩,(R Z3156 u121 121),Z6848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6858 u54 54) u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u119 Z1193 119),(R Z7341 u75 75),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2170,(R (R Z7825 u54 54) u118 118),Z2170,Z2170⟩,Z3211⟩,⟨⟨Z285,Z7006,Z285,Z285⟩,⟨(R u89 Z1499 89),(R Z7446 u77 77),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2376 112),Z3661⟩,⟨⟨Z605,(R (R Z7147 u54 54) u118 118),Z605,Z605⟩,⟨Z1808,Z7555,Z1808,Z1808⟩,(R u119 (R u113 Z2614 113) 119),Z4869⟩,⟨⟨Z1017,Z7251,Z1017,Z1017⟩,⟨(R Z1976 u118 118),Z7685,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2962,Z6754⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6896 u54 54) u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1250,(R Z7369 u75 75),Z1250,Z1250⟩,Z2209,Z3326⟩,⟨⟨Z320,(R Z7037 u75 75),Z320,Z320⟩,⟨(R u96 Z1559 96),(R Z7468 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2433 112),Z3765⟩,⟨⟨Z715,(R (R Z7173 u75 75) u77 77),Z715,Z715⟩,⟨Z1847,(R (R Z7592 u54 54) u118 118),Z1847,Z1847⟩,Z2675,Z5330⟩,⟨⟨Z1037,Z7275,Z1037,Z1037⟩,⟨Z2021,Z7748,Z2021,Z2021⟩,Z3003,(R (R (R Z6774 u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨Z175,(R Z6925 u75 75),Z175,Z175⟩,⟨(R u89 Z1342 89),(R (R (R Z7389 u54 54) u75 75) u118 118),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2273 112),Z3455⟩,⟨⟨Z383,(R Z7068 u77 77),Z383,Z383⟩,⟨(R u96 Z1644 96),Z7491,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2487 112),Z3850⟩,⟨⟨Z894,(R Z7193 u77 77),Z894,Z894⟩,⟨Z1870,Z7644,Z1870,Z1870⟩,(R u119 Z2815 119),(R (R (R Z6276 u54 54) u75 75) u118 118)⟩,⟨⟨(R Z1091 u81 81),(R (R Z7298 u75 75) u77 77),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u112 Z2074 112),Z7774,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3046 u121 121),Z6794⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6954 u54 54) u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 Z1401 89),(R Z7414 u77 77),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2329,Z3524⟩,⟨⟨(R u9 Z463 9),Z7110,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1750,Z7528,Z1750,Z1750⟩,(R u113 Z2557 113),Z4400⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z7215,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1923,(R (R Z7662 u54 54) u118 118),Z1923,Z1923⟩,(R u119 Z2872 119),(R Z6716 u77 77)⟩,⟨⟨Z1148,(R Z7320 u75 75),Z1148,Z1148⟩,⟨Z2136,Z7801,Z2136,Z2136⟩,Z3104,Z6823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z6863,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u32 Z1210 32),(R Z7355 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2178,Z7832,Z2178,Z2178⟩,(R u119 Z3252 119)⟩,⟨⟨Z289,(R (R Z7011 u54 54) u118 118),Z289,Z289⟩,⟨Z1507,(R Z7451 u77 77),Z1507,Z1507⟩,(R u112 Z2386 112),Z3670⟩,⟨⟨(R Z614 u75 75),Z7152,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1815,Z7564,Z1815,Z1815⟩,Z2628,Z4944⟩,⟨⟨Z1022,Z7256,Z1022,Z1022⟩,⟨Z1990,Z7734,Z1990,Z1990⟩,Z2986,Z6761⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6907,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7374 u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,Z2226,Z3351⟩,⟨⟨Z334,(R (R Z7048 u54 54) u118 118),Z334,Z334⟩,⟨(R u96 Z1599 96),(R Z7473 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2437 112),Z3773⟩,⟨⟨(R Z721 u77 77),(R Z7179 u75 75),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1852,(R (R Z7607 u54 54) u118 118),Z1852,Z1852⟩,Z2679,Z5409⟩,⟨⟨Z1041,Z7281,Z1041,Z1041⟩,⟨(R u48 Z2032 48),Z7753,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3015,(R Z6779 u77 77)⟩⟩,⟨⟨⟨Z184,(R Z6930 u75 75),Z184,Z184⟩,⟨Z1350,(R Z7396 u75 75),Z1350,Z1350⟩,(R u112 Z2280 112),Z3493⟩,⟨⟨Z391,(R Z7075 u77 77),Z391,Z391⟩,⟨(R u96 Z1652 96),Z7499,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3856⟩,⟨⟨Z920,(R Z7199 u77 77),Z920,Z920⟩,⟨(R (R Z1894 u5 5) u33 33),Z7649,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u119 Z2828 119),(R (R (R Z6332 u54 54) u77 77) u118 118)⟩,⟨⟨Z1101,(R (R Z7304 u75 75) u77 77),Z1101,Z1101⟩,⟨(R u9 Z2087 9),Z7779,(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3052,(R (R Z6801 u54 54) u118 118)⟩⟩,⟨⟨⟨Z247,Z6969,Z247,Z247⟩,⟨(R u96 Z1444 96),(R Z7420 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2338,Z3618⟩,⟨⟨Z497,Z7129,Z497,Z497⟩,⟨Z1760,(R (R Z7534 u54 54) u118 118),Z1760,Z1760⟩,(R u49 Z2577 49),Z4734⟩,⟨⟨Z970,Z7221,Z970,Z970⟩,⟨Z1931,Z7667,Z1931,Z1931⟩,(R Z2892 u118 118),Z6724⟩,⟨⟨(R u119 Z1178 119),(R Z7326 u75 75),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2146,Z7806,Z2146,Z2146⟩,Z3139,Z6828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1235 96),(R Z7360 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2184,Z7841,Z2184,Z2184⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z296,(R (R Z7022 u54 54) u118 118),Z296,Z296⟩,⟨(R u32 Z1531 32),(R Z7455 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2390 112),Z3710⟩,⟨⟨(R u9 Z625 9),Z7157,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1820,Z7569,Z1820,Z1820⟩,(R Z2652 u50 50),Z5065⟩,⟨⟨Z1027,(R (R Z7260 u54 54) u118 118),Z1027,Z1027⟩,⟨Z2010,Z7739,Z2010,Z2010⟩,Z2990,(R Z6765 u75 75)⟩⟩,⟨⟨⟨Z158,Z6914,Z158,Z158⟩,⟨(R Z1330 u25 25),(R (R (R Z7378 u54 54) u75 75) u118 118),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R Z2237 u75 75),Z3372⟩,⟨⟨Z350,(R Z7058 u75 75),Z350,Z350⟩,⟨(R u96 Z1603 96),(R Z7478 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2474 112),Z3799⟩,⟨⟨(R Z774 u77 77),(R (R (R Z7183 u54 54) u75 75) u118 118),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1859,(R (R Z7613 u54 54) u118 118),Z1859,Z1859⟩,(R u49 Z2699 49),Z5706⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z7286 u54 54) u118 118),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u112 Z2058 112),(R (R Z7760 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3023,(R Z6784 u77 77)⟩⟩,⟨⟨⟨Z189,(R Z6937 u77 77),Z189,Z189⟩,⟨Z1369,(R Z7402 u77 77),Z1369,Z1369⟩,(R u112 Z2287 112),Z3500⟩,⟨⟨Z405,(R Z7080 u77 77),Z405,Z405⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7504,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2511 113),Z3869⟩,⟨⟨(R Z930 u81 81),Z7203,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1901,Z7653,Z1901,Z1901⟩,(R u119 Z2834 119),(R Z6347 u77 77)⟩,⟨⟨Z1127,(R Z7308 u75 75),Z1127,Z1127⟩,⟨(R u9 Z2096 9),Z7785,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3087,Z6806⟩⟩,⟨⟨⟨Z267,(R (R Z6977 u54 54) u118 118),Z267,Z267⟩,⟨(R u96 Z1451 96),(R Z7427 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R Z2346 u77 77),Z3639⟩,⟨⟨(R Z507 u73 73),Z7134,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1765,(R (R Z7541 u54 54) u118 118),Z1765,Z1765⟩,(R u49 Z2590 49),Z4761⟩,⟨⟨(R Z988 u81 81),Z7230,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1954,Z7672,Z1954,Z1954⟩,(R u49 Z2904 49),Z6741⟩,⟨⟨Z1185,(R Z7331 u75 75),Z1185,Z1185⟩,⟨Z2156,(R (R Z7811 u54 54) u118 118),Z2156,Z2156⟩,Z3151,(R (R Z6843 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z6881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1242 96),(R Z7364 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2197,(R (R Z7848 u54 54) u118 118),Z2197,Z2197⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z300,(R (R Z7030 u54 54) u118 118),Z300,Z300⟩,⟨(R u96 Z1549 96),(R Z7460 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2429 112),Z3760⟩,⟨⟨Z671,(R (R Z7164 u54 54) u118 118),Z671,Z671⟩,⟨Z1828,(R (R Z7573 u54 54) u118 118),Z1828,Z1828⟩,Z2669,Z5198⟩,⟨⟨Z1031,(R (R Z7267 u54 54) u118 118),Z1031,Z1031⟩,⟨Z2016,(R (R Z7743 u54 54) u118 118),Z2016,Z2016⟩,(R Z2996 u121 121),(R Z6770 u75 75)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6919 u75 75),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u89 Z1338 89),(R (R (R Z7383 u54 54) u75 75) u118 118),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R Z2241 u75 75),Z3388⟩,⟨⟨Z377,(R (R (R Z7063 u54 54) u75 75) u118 118),Z377,Z377⟩,⟨(R u96 Z1607 96),(R Z7486 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2478 112),Z3831⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7188 u77 77),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1865,(R (R Z7624 u54 54) u118 118),Z1865,Z1865⟩,(R u119 (R u113 Z2720 113) 119),(R Z6245 u75 75)⟩,⟨⟨Z1070,(R (R Z7293 u75 75) u77 77),Z1070,Z1070⟩,⟨(R u112 Z2067 112),Z7768,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3033,(R Z6790 u77 77)⟩⟩,⟨⟨⟨Z193,(R Z6943 u77 77),Z193,Z193⟩,⟨(R u89 Z1390 89),(R Z7408 u77 77),(R u89 Z1390 89),(R u89 Z1390 89)⟩,Z2314,Z3506⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R (R Z7090 u54 54) u118 118),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7511,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2550 113),Z4028⟩,⟨⟨(R Z934 u81 81),(R (R Z7210 u54 54) u118 118),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1918,Z7658,Z1918,Z1918⟩,(R u119 Z2838 119),(R (R Z6475 u54 54) u118 118)⟩,⟨⟨(R Z1144 u118 118),(R Z7313 u75 75),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z2130 u121 121),Z7796,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3099,Z6819⟩⟩,⟨⟨⟨Z275,Z6998,Z275,Z275⟩,⟨(R u96 Z1458 96),(R Z7432 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2359 48),Z3645⟩,⟨⟨(R u9 Z516 9),Z7138,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R (R Z1789 u3 3) u33 33),Z7549,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,(R u113 Z2604 113),Z4791⟩,⟨⟨Z993,Z7235,Z993,Z993⟩,⟨Z1963,Z7677,Z1963,Z1963⟩,Z2947,(R Z6749 u77 77)⟩,⟨⟨(R u119 Z1189 119),(R Z7336 u75 75),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2166,Z7820,Z2166,Z2166⟩,(R Z3157 u121 121),Z6849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z6860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u119 Z1194 119),(R Z7342 u75 75),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2171,(R (R Z7826 u54 54) u118 118),Z2171,Z2171⟩,(R Z3235 u55 55)⟩,⟨⟨Z286,Z7007,Z286,Z286⟩,⟨Z1501,(R Z7447 u77 77),Z1501,Z1501⟩,(R u112 Z2377 112),Z3663⟩,⟨⟨Z606,Z7149,Z606,Z606⟩,⟨Z1812,Z7556,Z1812,Z1812⟩,(R u113 Z2615 113),Z4923⟩,⟨⟨Z1018,(R (R Z7252 u54 54) u118 118),Z1018,Z1018⟩,⟨Z1977,Z7686,Z1977,Z1977⟩,(R Z2968 u50 50),Z6757⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6901 u75 75),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u89 Z1281 89),(R Z7370 u75 75),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2212,Z3328⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z7038 u77 77),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1560 96),(R (R (R Z7469 u54 54) u77 77) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2434 112),Z3767⟩,⟨⟨Z716,(R Z7174 u75 75),Z716,Z716⟩,⟨Z1848,Z7595,Z1848,Z1848⟩,Z2676,Z5374⟩,⟨⟨Z1038,Z7277,Z1038,Z1038⟩,⟨(R u119 Z2022 119),(R (R Z7749 u54 54) u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3006,(R Z6776 u75 75)⟩⟩,⟨⟨⟨Z176,(R Z6926 u75 75),Z176,Z176⟩,⟨(R u89 Z1343 89),(R (R (R Z7390 u54 54) u75 75) u118 118),(R u89 Z1343 89),(R u89 Z1343 89)⟩,(R u112 Z2274 112),Z3488⟩,⟨⟨Z385,(R Z7069 u77 77),Z385,Z385⟩,⟨(R u96 Z1645 96),Z7493,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2495 49),Z3852⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7195 u77 77),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1871,Z7645,Z1871,Z1871⟩,(R u119 Z2816 119),(R Z6301 u77 77)⟩,⟨⟨(R Z1093 u81 81),(R (R Z7300 u75 75) u77 77),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u112 Z2076 112),Z7775,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3047 u121 121),Z6796⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6959,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1411 u75 75),(R Z7416 u77 77),(R Z1411 u75 75),(R Z1411 u75 75)⟩,Z2332,Z3525⟩,⟨⟨(R u9 Z466 9),Z7112,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1755,Z7529,Z1755,Z1755⟩,(R u113 Z2558 113),Z4452⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z7217,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1924,Z7664,Z1924,Z1924⟩,(R u119 Z2873 119),Z6718⟩,⟨⟨Z1160,(R Z7322 u75 75),Z1160,Z1160⟩,⟨Z2142,Z7802,Z2142,Z2142⟩,Z3105,(R (R Z6824 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6864 u54 54) u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1221 32),(R Z7356 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2180,(R (R Z7834 u54 54) u118 118),Z2180,Z2180⟩,(R u119 Z3254 119)⟩,⟨⟨Z293,Z7016,Z293,Z293⟩,⟨(R u89 Z1510 89),(R Z7452 u77 77),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u112 Z2387 112),Z3703⟩,⟨⟨(R Z616 u75 75),(R (R Z7153 u54 54) u118 118),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1817,Z7565,Z1817,Z1817⟩,(R Z2649 u50 50),Z4969⟩,⟨⟨Z1023,Z7257,Z1023,Z1023⟩,⟨Z2004,Z7735,Z2004,Z2004⟩,Z2987,Z6762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6910,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7375 u75 75),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,Z2227,Z3352⟩,⟨⟨Z347,Z7052,Z347,Z347⟩,⟨(R u96 Z1600 96),(R (R (R Z7474 u54 54) u77 77) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2471 48),Z3774⟩,⟨⟨Z735,(R Z7180 u75 75),Z735,Z735⟩,⟨Z1854,Z7610,Z1854,Z1854⟩,Z2680,Z5470⟩,⟨⟨Z1042,Z7282,Z1042,Z1042⟩,⟨(R u48 Z2044 48),(R (R Z7754 u54 54) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3018,(R Z6780 u77 77)⟩⟩,⟨⟨⟨Z185,(R Z6932 u77 77),Z185,Z185⟩,⟨Z1353,(R Z7397 u75 75),Z1353,Z1353⟩,(R u112 Z2281 112),Z3495⟩,⟨⟨Z392,(R Z7076 u77 77),Z392,Z392⟩,⟨(R u96 Z1658 96),Z7500,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2506 113),Z3861⟩,⟨⟨Z923,(R Z7200 u77 77),Z923,Z923⟩,⟨(R (R Z1896 u5 5) u33 33),Z7650,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u119 Z2831 119),(R Z6337 u77 77)⟩,⟨⟨Z1122,(R (R Z7305 u75 75) u77 77),Z1122,Z1122⟩,⟨(R u9 Z2090 9),Z7780,(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3054,Z6803⟩⟩,⟨⟨⟨Z261,Z6972,Z261,Z261⟩,⟨(R u96 Z1445 96),(R Z7421 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R Z2343 u77 77),Z3632⟩,⟨⟨Z501,Z7130,Z501,Z501⟩,⟨Z1761,Z7537,Z1761,Z1761⟩,(R u49 Z2578 49),Z4737⟩,⟨⟨(R Z984 u81 81),(R (R Z7222 u54 54) u118 118),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1937,(R (R Z7668 u54 54) u118 118),Z1937,Z1937⟩,(R u49 Z2895 49),Z6729⟩,⟨⟨Z1180,(R (R (R Z7327 u54 54) u75 75) u118 118),Z1180,Z1180⟩,⟨Z2150,Z7807,Z2150,Z2150⟩,Z3141,Z6839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1236 96),(R Z7361 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2185,Z7842,Z2185,Z2185⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z297,Z7025,Z297,Z297⟩,⟨(R u96 Z1546 96),(R (R (R Z7456 u54 54) u77 77) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2406 48),Z3719⟩,⟨⟨(R u9 Z630 9),(R (R Z7158 u54 54) u118 118),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1821,Z7570,Z1821,Z1821⟩,Z2666,Z5095⟩,⟨⟨Z1028,Z7263,Z1028,Z1028⟩,⟨(R u119 Z2013 119),Z7740,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R Z2993 u121 121),(R Z6766 u75 75)⟩⟩,⟨⟨⟨Z159,Z6916,Z159,Z159⟩,⟨(R u89 Z1335 89),(R Z7380 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R Z2238 u75 75),Z3375⟩,⟨⟨Z351,(R Z7059 u75 75),Z351,Z351⟩,⟨(R u96 Z1604 96),(R (R (R Z7480 u54 54) u77 77) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2475 112),Z3800⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7185 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1860,Z7616,Z1860,Z1860⟩,(R u49 Z2700 49),Z6143⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z7290,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u112 Z2061 112),(R (R Z7762 u54 54) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3025,(R Z6786 u77 77)⟩⟩,⟨⟨⟨Z190,(R Z6939 u77 77),Z190,Z190⟩,⟨Z1378,(R Z7404 u77 77),Z1378,Z1378⟩,Z2295,Z3501⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z7081 u77 77),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7506,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2513 113),Z3872⟩,⟨⟨(R Z931 u81 81),Z7205,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1905,Z7654,Z1905,Z1905⟩,(R u119 Z2835 119),Z6465⟩,⟨⟨Z1133,(R Z7310 u75 75),Z1133,Z1133⟩,⟨(R u9 Z2102 9),(R (R Z7788 u54 54) u118 118),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3088,Z6808⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6980,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),(R Z7428 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2347 u77 77),Z3641⟩,⟨⟨(R Z508 u73 73),Z7135,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1770,Z7544,Z1770,Z1770⟩,(R u49 Z2591 49),Z4768⟩,⟨⟨Z989,Z7231,Z989,Z989⟩,⟨Z1955,(R (R Z7673 u54 54) u118 118),Z1955,Z1955⟩,(R u49 Z2907 49),Z6745⟩,⟨⟨Z1186,(R Z7333 u75 75),Z1186,Z1186⟩,⟨Z2159,Z7815,Z2159,Z2159⟩,(R Z3152 u121 121),Z6846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z6882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1244 96),(R (R (R Z7365 u54 54) u75 75) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2203,Z7852,Z2203,Z2203⟩,Z3318⟩,⟨⟨Z308,Z7034,Z308,Z308⟩,⟨(R u96 Z1556 96),(R (R (R Z7463 u54 54) u77 77) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2430 112),Z3761⟩,⟨⟨Z676,(R (R Z7165 u54 54) u118 118),Z676,Z676⟩,⟨Z1834,Z7576,Z1834,Z1834⟩,Z2671,Z5225⟩,⟨⟨Z1034,Z7270,Z1034,Z1034⟩,⟨(R u119 Z2017 119),Z7745,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R Z2997 u121 121),(R Z6771 u75 75)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6922 u75 75),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 Z1339 89),(R Z7385 u75 75),(R u89 Z1339 89),(R u89 Z1339 89)⟩,(R u48 Z2253 48),Z3393⟩,⟨⟨Z378,(R Z7065 u75 75),Z378,Z378⟩,⟨(R u96 Z1608 96),(R Z7487 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2480 112),Z3842⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7189 u77 77),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1867,(R (R Z7625 u54 54) u118 118),Z1867,Z1867⟩,(R u113 Z2724 113),(R (R (R Z6273 u54 54) u75 75) u118 118)⟩,⟨⟨Z1071,(R (R Z7294 u75 75) u77 77),Z1071,Z1071⟩,⟨(R u112 Z2070 112),Z7769,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3035,(R Z6791 u77 77)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6944 u77 77),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,(R Z7409 u77 77),Z1395,Z1395⟩,Z2315,Z3517⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R (R Z7102 u54 54) u118 118),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7524,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2551 113),Z4296⟩,⟨⟨Z936,Z7212,Z936,Z936⟩,⟨Z1919,Z7659,Z1919,Z1919⟩,(R u119 Z2839 119),Z6645⟩,⟨⟨(R Z1145 u118 118),(R Z7314 u75 75),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7797,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3100,Z6820⟩⟩,⟨⟨⟨Z276,Z6999,Z276,Z276⟩,⟨Z1466,(R Z7433 u77 77),Z1466,Z1466⟩,(R u48 Z2360 48),Z3647⟩,⟨⟨(R u9 Z528 9),(R (R Z7140 u54 54) u118 118),(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R (R Z1791 u3 3) u33 33),Z7551,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R u113 Z2605 113),Z4806⟩,⟨⟨Z999,Z7236,Z999,Z999⟩,⟨Z1968,(R (R Z7679 u54 54) u118 118),Z1968,Z1968⟩,Z2950,Z6750⟩,⟨⟨(R u119 Z1190 119),(R Z7337 u75 75),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2167,Z7821,Z2167,Z2167⟩,(R Z3206 u118 118),(R (R Z6851 u54 54) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26914 ok26914)
