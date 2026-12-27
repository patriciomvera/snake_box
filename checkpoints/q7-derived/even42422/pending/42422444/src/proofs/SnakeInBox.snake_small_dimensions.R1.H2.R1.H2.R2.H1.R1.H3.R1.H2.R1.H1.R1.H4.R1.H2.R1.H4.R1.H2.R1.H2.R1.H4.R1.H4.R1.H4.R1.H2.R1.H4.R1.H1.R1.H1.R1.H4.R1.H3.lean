import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s33850 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 7896125297933001785398) (lf 11342766245) (lf 11342766245)) (node (lf 119310502125705) (lf 108862456250436) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846250187) (lf 9002749780780306956310) (lf 16846250187) (lf 16846250187))) (node (node (lf 95117487743109) (lf 9371648630159615164432) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702673) (lf 9371927887421373104206) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 639585918440816648) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004367540) (lf 891802893421166628) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 46731190542357) (lf 9371909843336049639448) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 1157540562351046668) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 8781451896792614846476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243729007) (lf 9002920932959310135346) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1286173) (lf 9371864816135868874792) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 1157533965952270358) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 945833994321805326) (lf 14967070927) (lf 14967070927)) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 12483674284) (lf 9371909859828724056118) (lf 12483674284) (lf 12483674284)) (node (lf 44535388921925) (lf 1157536168196784198) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 909809593067536406) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080514063) (lf 7822239221555506102288) (lf 2080514063) (lf 2080514063)) (node (lf 837769598330101906) (lf 9372026973210245202010) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 133605092925651) (lf 9224110701968642834440) (lf 133605092925651) (lf 133605092925651)) (node (lf 135805995245751) (lf 1071946878650515492) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118207768879251) (lf 8855247889082935050268) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622839) (lf 801729253887852558) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 1098955282677858316) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 1126008766681628740) (lf 2105473) (lf 2105473))) (node (node (lf 14966579351) (lf 9371927868729675431980) (lf 14966579351) (lf 14966579351)) (node (lf 516145) (lf 141298250580004) (lf 516145) (lf 516145)) (node (lf 1827025) (lf 909817289648668692) (lf 1827025) (lf 1827025)) (lf 3359023))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 9371873833230728282170) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1107996569813041226) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242032) (lf 1098960780235997206) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 96217938911367) (lf 9298275985030361579536) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025331) (lf 1157507576733286408) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206611) (lf 945830695786921992) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130745) (lf 1107976775717650470) (lf 16712130745) (lf 16712130745))) (node (node (lf 1253401) (lf 6420223629252828135454) (lf 1253401) (lf 1253401)) (node (lf 12819325107) (lf 1107974028549603342) (lf 12819325107) (lf 12819325107)) (node (lf 138003407855819) (lf 9076473702282449567758) (lf 138003407855819) (lf 138003407855819)) (node (lf 3482023) (lf 1099009158747635780) (lf 3482023) (lf 3482023))) (node (node (lf 3557105701) (lf 9371873826633658515502) (lf 3557105701) (lf 3557105701)) (node (lf 2105521) (lf 91270270189606) (lf 2105521) (lf 2105521)) (node (lf 1990891) (lf 97863783038996) (lf 1990891) (lf 1990891)) (lf 3506497))) (node (node (node (lf 7379454313395251101828) (lf 1144021519950659638) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040452239) (lf 8855419052257054507084) (lf 16040452239) (lf 16040452239)) (node (lf 131405532684431) (lf 135250735710316) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 7748434241857140441124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072136) (lf 7527082313574408159256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 1125988426656464904) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415315) (lf 6125057699778824273932) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372081034555501134042) (lf 9224480013630762303526) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 972878685320454280) (lf 9298077834343338311710) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 141301337702420) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 7748434229762512535566) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 1098989367538319434) (lf 3326229) (lf 3326229))) (node (node (lf 96218610196615) (lf 9298077846437966217268) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211393167559) (lf 141299190104114) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 115455969345556) (lf 16040911015) (lf 16040911015)) (lf 3162451)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 9371864823832450269238) (lf 97318121808009) (lf 97318121808009)) (node (lf 972891882211819656) (lf 141301337702468) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68727060930637) (lf 7305658333195195957270) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552868493) (lf 7600770206279531741200) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 9372081009808703979598) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 74774038609928) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 9224263839749136498724) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1243039680132513813) (lf 6715326497336932417564) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9076653869361651925142) (lf 1098966829160628236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901719) (lf 945832893065232396) (lf 8120901719) (lf 8120901719)) (node (lf 69827243663423) (lf 8781596032871411892274) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 85837127663781805736230924) (lf 7527082324569524437036) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 1157540563022135318) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 1107963581578444814) (lf 17114587351) (lf 17114587351)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 9150666024534118629430) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 141300532609094) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191861423) (lf 1107967979624628246) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43432789811215) (lf 7379535378184181071888) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376620322962) (lf 9372081032898448162936) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8043744303020015894674) (lf 801715505026449416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372063017957968363702) (lf 9003083054849314373668) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 100615985488019) (lf 7896026204447548293148) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416524441) (lf 891801246435426318) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 801718802353127438) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 1098989367538040900) (lf 1056881) (lf 1056881))) (node (node (lf 122606218043535) (lf 7600869301964008489006) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564857) (lf 1157540563961659428) (lf 1564857) (lf 1564857)) (node (lf 1810641) (lf 1098968476816801812) (lf 1810641) (lf 1810641)) (lf 3277107))) (node (node (node (lf 84122371432581) (lf 954870333587488792) (lf 84122371432581) (lf 84122371432581)) (node (lf 61027123585039) (lf 9372026955618059157562) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197523471) (lf 115459526328402) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194289) (lf 747687702660694052) (lf 16175194289) (lf 16175194289))) (node (node (lf 783713206245908614) (lf 7895909108658213191704) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025317) (lf 88519813398536) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154915848402) (lf 639588117464072204) (lf 134154915848402) (lf 134154915848402)) (node (lf 9445854497302812229816) (lf 9002902911963730853926) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945346057) (lf 7822203200455068467230) (lf 48929945346057) (lf 48929945346057)) (node (lf 16845889723) (lf 141297310679060) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029675210) (lf 7305649321597894688782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 909835983628353606) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063557) (lf 9298276001523035996206) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 909818394999078950) (lf 1663171) (lf 1663171)) (node (lf 958573) (lf 111055641018388) (lf 958573) (lf 958573)) (lf 3342661))) (node (node (node (lf 122893) (lf 1135020368882270286) (lf 122893) (lf 122893)) (node (lf 131404458745999) (lf 9372026965513663807564) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781587041621250719886) (lf 1157559260625666158) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 68727597867061) (lf 9076599815166644076580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697043081) (lf 7379517368183718068248) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957911) (lf 141296639574028) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 7453223273088327909388) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298289549712696230074) (lf 97863783186482) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643859) (lf 9371873817837565493278) (lf 12550643859) (lf 12550643859)) (node (lf 12685107357) (lf 141303619682324) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 891790796243107854) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 9076897073632771997770) (lf 3326231) (lf 3326231))) (node (node (lf 1035923583082487942) (lf 8855392017465150701620) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489772093634) (lf 1157536166854606898) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711999657) (lf 130849266565140) (lf 16711999657) (lf 16711999657)) (lf 3293523)))) (node (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (node (lf 11342749833) (lf 9150512902146787754038) (lf 11342749833) (lf 11342749833)) (node (lf 120410416455883) (lf 141303216980036) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 9076545764274534137878) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 9371720687753653223440) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 9372081013107238862932) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 738665110243147784) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537923154006) (lf 9002920925262728740900) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 47832447000599) (lf 7527046286976412385308) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639543) (lf 88520215658510) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 1107962482066489356) (lf 8120901705) (lf 8120901705)) (node (lf 140204578889967) (lf 1098976173398786098) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 990895282853224588) (lf 7896125292435443646508) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 1098966829831716886) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 82467935666196) (lf 17114587295) (lf 17114587295)) (lf 3408169))) (node (node (node (lf 40133852274697) (lf 3195259) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686309) (lf 9372062982216054931510) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082829) (lf 1107994370789785670) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773255855) (lf 909809595349286934) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5301985295) (lf 7896125277042280857616) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 141303753916449) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 909801896486141960) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 801731997700866086) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532423) (lf 7822338307344378200092) (lf 118208171532423) (lf 118208171532423)) (node (lf 1531963) (lf 945844441963970574) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 1098956382188765198) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 1071972167417741380) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 7600977388355065577518) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 1157555957124677668) (lf 1548473) (lf 1548473)) (node (lf 2105561) (lf 945847186716147732) (lf 2105561) (lf 2105561)) (lf 3424565))) (node (node (node (lf 110511187370117) (lf 954870335466537012) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040468655) (lf 9372081006510169096264) (lf 16040468655) (lf 16040468655)) (node (lf 114912858267791) (lf 1157559258746617938) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662547) (lf 747687705345048612) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837191354310790) (lf 7600770210677578252312) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1098981675520925874) (lf 1157540562082611208) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48934106587159) (lf 801717702841499660) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727731871803) (lf 8781596026274342125606) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 101715094462601) (lf 7896017198347805163550) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056379) (lf 141298384551956) (lf 2056379) (lf 2056379)) (node (lf 8389369947) (lf 8781388847497343172622) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 945864780647383110) (lf 3375377) (lf 3375377))) (node (node (lf 98967322140804) (lf 7896026217641687826484) (lf 98967322140804) (lf 98967322140804)) (node (lf 5704851525) (lf 91270270517286) (lf 5704851525) (lf 5704851525)) (node (lf 958501) (lf 134148203773972) (lf 958501) (lf 958501)) (lf 3260743))) (node (node (node (lf 1946296333) (lf 1080983770423492698) (lf 1946296333) (lf 1946296333)) (node (lf 3288719377) (lf 8043744299713359953998) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 1157562559563251828) (lf 5436465225) (lf 5436465225)) (node (lf 8389566549) (lf 945846087204765732) (lf 8389566549) (lf 8389566549))) (node (node (lf 7674638256168252833928) (lf 7822320290746845429784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669463) (lf 1157515273583230988) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 9002749775282748817420) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 1125997771565334578) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698143891) (lf 9372026940224896368670) (lf 14698143891) (lf 14698143891)) (node (lf 16980091061) (lf 1157515274254319638) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 1071934784022282254) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 1108000964973789266) (lf 3490073) (lf 3490073))) (node (node (lf 22542605918217) (lf 9298239976024551850036) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 141299190431794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549855944) (lf 6125057705276382412822) (lf 136355549855944) (lf 136355549855944)) (lf 3178845)))) (node (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 12550791341) (lf 9371900852629469298742) (lf 12550791341) (lf 12550791341)) (node (lf 1053955576194228418) (lf 141303753916484) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 69826438094895) (lf 7748434234160559046678) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 918828892453732493) (lf 7379508356586416799760) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 168229171806259) (lf 9372026971011221946454) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823237144659) (lf 738665112927502344) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775538391) (lf 8781596025174830497828) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1252047979033067543) (lf 9371729701549977747484) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639513) (lf 738678859104550926) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 909804097791148044) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099734106302) (lf 945864778902454340) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960982613844549654) (lf 8043735273822407524396) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819226783) (lf 1157562553255018518) (lf 12819226783) (lf 12819226783)) (node (lf 729169) (lf 747687700647411732) (lf 729169) (lf 729169)) (lf 3522857))) (node (node (node (lf 1188989885655154697) (lf 3391869) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12684992653) (lf 9371864826031473524794) (lf 12684992653) (lf 12684992653)) (node (lf 990906280989769868) (lf 1157540566511796298) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9372026984762365821102) (lf 945838392368316438) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113809185431687) (lf 9371873810140984098832) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 725157614459142152) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 1107960283043233800) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710125068344) (lf 945847186716393510) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 7896026205551489900690) (lf 9371864809538799108124) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685107379) (lf 1071945231530573838) (lf 12685107379) (lf 12685107379)) (node (lf 122610245066955) (lf 7305586271203111387150) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 130849266565188) (lf 3318163) (lf 3318163))) (node (node (lf 1319065) (lf 7896134300734210031662) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 1125990077601628196) (lf 1515697) (lf 1515697)) (node (lf 9445732885817342951584) (lf 97861098684436) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3350935))) (node (node (node (lf 110512261177481) (lf 1135014320561684532) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745419407) (lf 9150539935839179931724) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 130852689133676) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 9224119724561060380708) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 7527046284777389129752) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 1098966828892192776) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 675616914483101708) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633724986) (lf 1098969576329019430) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 828750302635278472) (lf 9150404802561591132190) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107771) (lf 17247535124) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 747675608032788494) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 9224471024023693590598) (lf 3490065) (lf 3490065))) (node (node (lf 161631296618535) (lf 9297996781644673400884) (lf 161631296618535) (lf 161631296618535)) (node (lf 1468220762757857351) (lf 1107976778603741222) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892551) (lf 108858899480596) (lf 1892551) (lf 1892551)) (lf 3490121))) (node (node (node (lf 42333143965709) (lf 5829855753602429288464) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703081) (lf 9371909873022863589454) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 630578719186059272) (lf 7583965257) (lf 7583965257)) (node (lf 136905641320629) (lf 1107975676206022692) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1466515) (lf 9298077831044803428376) (lf 1466515) (lf 1466515)) (node (lf 135801968418983) (lf 141296639967244) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 747674511205515276) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 9076689894855773044786) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119857371906194) (lf 7379517376979811090472) (lf 119857371906194) (lf 119857371906194)) (node (lf 1564735) (lf 1157522970835828758) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 7748524301755060109326) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 1108019656671527020) (lf 3490077) (lf 3490077))) (node (node (lf 10920724719606218129416) (lf 9297996782744185028662) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12101460473106039095304) (lf 1157559256599134258) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136355549610152) (lf 7453223278585886048278) (lf 136355549610152) (lf 136355549610152)) (lf 3473761))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 8855355989767643299894) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 141300532297796) (lf 13490512009) (lf 13490512009)) (node (lf 2056427) (lf 9076536757075279380502) (lf 2056427) (lf 2056427))) (node (node (lf 112709673787525) (lf 6715326490739862650896) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686383) (lf 9298239990318203011150) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 7453124191697502322696) (lf 16174948559) (lf 16174948559)) (node (lf 1135041812513849524) (lf 8781541981979301953572) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46732801155093) (lf 9298140881439586730008) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 88520082161676) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 9224173754562449391628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243728991) (lf 9076707909254282559538) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 51129237020685) (lf 8043708250025619996712) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309023) (lf 909815645481811990) (lf 4228309023) (lf 4228309023)) (node (lf 17114587355) (lf 9076743918260092289038) (lf 17114587355) (lf 17114587355)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 15704899756) (lf 9150566945342316298294) (lf 15704899756) (lf 15704899756)) (node (lf 59928820162635) (lf 945864784204152902) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507192090799) (lf 945838390623371286) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3154255887) (lf 7896026197850478526480) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620331187) (lf 9372081016405773746266) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 118211795902611) (lf 747672309497905160) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204310323383) (lf 1098968476817391652) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118208171548823) (lf 9297969746852769595420) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622761) (lf 1157522970298957838) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 1107962482066817036) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 945866977925742660) (lf 1056895) (lf 1056895))) (node (node (lf 12819095695) (lf 9372026947921477763116) (lf 12819095695) (lf 12819095695)) (node (lf 499761) (lf 891802896977936420) (lf 499761) (lf 499761)) (node (lf 2105567) (lf 945846087204503572) (lf 2105567) (lf 2105567)) (lf 3162419))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060967) (lf 8043744288718243676218) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556295) (lf 1157560357721391178) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323012656) (lf 1107967979624955926) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113810124955783) (lf 9372080975723843518480) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915996995749) (lf 738678858701897736) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269854716114) (lf 1098953083654602760) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16712114393) (lf 1125991174495567910) (lf 16712114393) (lf 16712114393))) (node (node (lf 13745439023113) (lf 6715371534432717832222) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325107) (lf 1157560353694859278) (lf 12819325107) (lf 12819325107)) (node (lf 14698569931) (lf 6125057700878335901710) (lf 14698569931) (lf 14698569931)) (node (lf 3514795) (lf 1108019656671526980) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681447624741) (lf 9150548926545760272430) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 141298384797734) (lf 2105505) (lf 2105505)) (node (lf 1925315) (lf 1071954575231434772) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 7379454317793297612932) (lf 1144026468625399884) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015105872015) (lf 9298140910026889052236) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 141303753916524) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007157) (lf 801730900873592868) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849055752) (lf 7822230218754297856024) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 1157562552315494408) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 6567779557548658819084) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372081034555501134010) (lf 891810587452407858) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10671595667) (lf 9371864810638310735902) (lf 10671595667) (lf 10671595667)) (node (lf 8389107741) (lf 17247862804) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 801718806245687310) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 1107996566927278154) (lf 3211543) (lf 3211543))) (node (node (lf 100617059360903) (lf 9371864822732938641460) (lf 100617059360903) (lf 100617059360903)) (node (lf 113812943986823) (lf 891810593559330866) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 1071972167417741332) (lf 16577781959) (lf 16577781959)) (lf 3195219)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 7896134305132256542774) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 10805411908) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 7748380190965030502422) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049477) (lf 7895918111459421437968) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879653521) (lf 8855419056655101018196) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 6051207670890045292552) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 7748542328248197529636) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1237015) (lf 7379409283991684235292) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1107974028415385612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 76973062258700) (lf 5973401625) (lf 5973401625)) (node (lf 69826975227999) (lf 9002956961756329164850) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12684861581) (lf 8855247897879028072492) (lf 12684861581) (lf 12684861581)) (node (lf 12819325111) (lf 88520753250326) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 1125977980356362254) (lf 14967038111) (lf 14967038111)) (lf 3260711))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 9298239977124063477814) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625469003) (lf 1157555959406379078) (lf 59929625469003) (lf 59929625469003)) (node (lf 140203773485263) (lf 7453376400973216923670) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43433863553039) (lf 7527172381168909221904) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 141296371245064) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 7453286321284087955464) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372063017957968232630) (lf 9076897052742051069988) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118208171532435) (lf 9371765730346996776988) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622825) (lf 1157533965415399438) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978123) (lf 78069889138702) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105599) (lf 1107996566926999620) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843072142) (lf 7600878309163263246382) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564849) (lf 90170758889508) (lf 1564849) (lf 1564849)) (node (lf 2105565) (lf 1107975676205760532) (lf 2105565) (lf 2105565)) (lf 3309875))) (node (node (node (lf 92918464454789) (lf 954870333855924252) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328850567662002190) (lf 9372080998813587701818) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912858300615) (lf 141301337915474) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011731607728) (lf 7305658340891777351716) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 927828394321764486) (lf 9297861658262689251352) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702859460773) (lf 141296371531784) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184283858) (lf 639588120148426764) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056315) (lf 9076689888258703278118) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 7895990176750040891422) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1532083) (lf 90170758299668) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 7453223274187839537166) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 8781560015069509140550) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499013) (lf 9372062977818008420398) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 1157536166049300518) (lf 1728707) (lf 1728707)) (node (lf 892997) (lf 115454224400404) (lf 892997) (lf 892997)) (lf 3162439))) (node (node (node (lf 614413) (lf 1144027568137027662) (lf 614413) (lf 614413)) (node (lf 8781505959783715618958) (lf 9298276018015710412876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 1157560360137310318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131093) (lf 9224173767756588924964) (lf 8121131093) (lf 8121131093))) (node (node (lf 7674566190327676371080) (lf 7527091320773662916632) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669491) (lf 725162012774154252) (lf 135802102669491) (lf 135802102669491)) (node (lf 122609976631495) (lf 7748371178268217606156) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372076526007534436538) (lf 1071954575231582258) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14698127507) (lf 8855401012569777553438) (lf 14698127507) (lf 14698127507)) (node (lf 16980091067) (lf 141303753916436) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 909805195021025294) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 9224471026222716846154) (lf 3408153) (lf 3408153))) (node (node (lf 1035927981128999046) (lf 9298113875234985246772) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7896134315035445444742) (lf 945853789087875122) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503794345) (lf 134148204101652) (lf 15503794345) (lf 15503794345)) (lf 3342675)))) (node (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (node (lf 11879653513) (lf 9298086854736732602422) (lf 11879653513) (lf 11879653513)) (node (lf 129206509478091) (lf 134151224066116) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574799) (lf 801723201607843862) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 774704907479523460) (lf 7822203192758487072784) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 32439284441139) (lf 9298140915524447191126) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 7305649318299359805448) (lf 1728595) (lf 1728595)) (node (lf 1684415537923153974) (lf 9076707901557701165092) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 47832447049751) (lf 9371720694350722990108) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 141296773791758) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 1125976880844406796) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 1107983372787744818) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1302559) (lf 8043699245025388494892) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 1157559254720086038) (lf 12819292335) (lf 12819292335)) (node (lf 778333) (lf 945838390622994452) (lf 778333) (lf 778333)) (lf 3424553))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686285) (lf 9372080996614564446262) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849485) (lf 1157560357452955718) (lf 121509793849485) (lf 121509793849485)) (node (lf 9372026984762366017742) (lf 8781559988681230073878) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43433863667727) (lf 9371864802941729341456) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 141304022384673) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 74774039003144) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 801732000385220646) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 7896125283639350624284) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624193450035) (lf 1157540562485264398) (lf 67624193450035) (lf 67624193450035)) (node (lf 14832853203) (lf 6051207674188580175886) (lf 14832853203) (lf 14832853203)) (node (lf 3187075) (lf 1098993765584617540) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 8043699246124900122670) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 1098968479837356068) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 91266713174036) (lf 1777825) (lf 1777825)) (lf 3359031))) (node (node (node (lf 110512261111941) (lf 963877534721294388) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318524477583) (lf 9298086866831360507980) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 1108000967859552338) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662515) (lf 8781397866791225835556) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 7895918115857467949080) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319140) (lf 88519813726216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426915254343) (lf 76970377510924) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827243499579) (lf 9002956955159259398182) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119307280507017) (lf 7527091324072197799966) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124085) (lf 141299189956628) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 9002749776382260445198) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 1098987168515063878) (lf 3408145) (lf 3408145))) (node (node (lf 98967590576260) (lf 8855256909476329340980) (lf 98967590576260) (lf 98967590576260)) (node (lf 5704884293) (lf 141298385125414) (lf 5704884293) (lf 5704884293)) (node (lf 565285) (lf 135247849619476) (lf 565285) (lf 565285)) (lf 3293511))) (node (node (node (lf 5167521805) (lf 1144034165206794330) (lf 5167521805) (lf 5167521805)) (node (lf 7583703087) (lf 8855401038958056620110) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 1157562559697469558) (lf 7583965263) (lf 7583965263)) (node (lf 8389566517) (lf 90167201792036) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237139) (lf 7896107267041817853976) (lf 1237139) (lf 1237139)) (node (lf 105015642841255) (lf 747686058225090572) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116164759) (lf 9076536751577721241612) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792886373586534460) (lf 7748524321546269409330) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373279) (lf 9372080983420424912926) (lf 14698373279) (lf 14698373279)) (node (lf 12684992669) (lf 747686058896179222) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 1098956382189158414) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 1126015363751706706) (lf 3375389) (lf 3375389))) (node (node (lf 26940786663433) (lf 9372026952319524274228) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1071954578654478386) (lf 1646665) (lf 1646665)) (node (lf 136355549855912) (lf 6567779563046216957974) (lf 136355549855912) (lf 136355549855912)) (lf 3318163)))) (node (node (node (node (lf 11208302727) (lf 3277175) (lf 11208302727) (lf 11208302727)) (node (lf 15772016813) (lf 8855401025763917086774) (lf 15772016813) (lf 15772016813)) (node (lf 1053962173263995074) (lf 137449758998596) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1648386740367253550) (lf 801723204292198422) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 918828892453707908) (lf 7379517363785671557136) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102816619602099) (lf 9298276023513268551766) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823505580115) (lf 8781388844198808289288) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672183) (lf 9002956954059747770404) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047979033116695) (lf 7379508363183486566428) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639157) (lf 1157515273717448718) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 9076707888363561631756) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099733975230) (lf 108858899480644) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613844549646) (lf 9371900847131911159852) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325167) (lf 747687708901818404) (lf 17114325167) (lf 17114325167)) (node (lf 106390194915959185433296928) (lf 801730896981164052) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375405))) (node (node (node (lf 1188989886728896521) (lf 3416479) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 97318390243469) (lf 7896134307331279798330) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960038027404) (lf 111061479817290) (lf 120960038027404) (lf 120960038027404)) (node (lf 9372026984762097385646) (lf 9002956946363166375958) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 96217938927759) (lf 9298122862643030704144) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 1157503178686709768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 1125974681821151240) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130805) (lf 91266713419814) (lf 16712130805) (lf 16712130805))) (node (node (lf 7896026202252887867526) (lf 9371900838335818137628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548475) (lf 1157555955648282638) (lf 1548475) (lf 1548475)) (node (lf 14967070931) (lf 7453160223793056235534) (lf 14967070931) (lf 14967070931)) (node (lf 3350935) (lf 134148204101700) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 8043708253324154880046) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 1157562554194542628) (lf 1515681) (lf 1515681)) (node (lf 1925351) (lf 891810587452260372) (lf 1925351) (lf 1925351)) (lf 3408193))) (node (node (node (lf 110512261243017) (lf 1144021519816441908) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452263) (lf 9298113888429124780108) (lf 16040452263) (lf 16040452263)) (node (lf 122609439694991) (lf 141303216980076) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846315731) (lf 801730898189238308) (lf 16846315731) (lf 16846315731))) (node (node (lf 82208726765350394861289480) (lf 7822203197156533583896) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65425170161715) (lf 1157559253780561928) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907527) (lf 7453160222693544607756) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204713140443) (lf 1107976775717978150) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 972865490711134344) (lf 9371765731446508404766) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074909) (lf 108862456250388) (lf 4094074909) (lf 4094074909)) (node (lf 105181121517887267174711324) (lf 747675610717143054) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3522833) (lf 9224480031222948347974) (lf 3522833) (lf 3522833))) (node (node (lf 161631833489447) (lf 7822320306140008218676) (lf 161631833489447) (lf 161631833489447)) (node (lf 179225630408775) (lf 1157560355305472038) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892519) (lf 1098987168514752532) (lf 1892519) (lf 1892519)) (lf 3539273))) (node (node (node (lf 42334217707533) (lf 7379382255796850196496) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703057) (lf 8855419053356566134862) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 7453115184498247565320) (lf 5436416017) (lf 5436416017)) (node (lf 136905641074869) (lf 1125990074983940132) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1728659) (lf 9371864807339775852568) (lf 1728659) (lf 1728659)) (node (lf 135801968418967) (lf 891801246301208588) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 9002758782482003574796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606779068) (lf 7748542335944778924082) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 119859250970780) (lf 7896026211044618059816) (lf 119859250970780) (lf 119859250970780)) (node (lf 4228341807) (lf 88520752922646) (lf 4228341807) (lf 4228341807)) (node (lf 6375989279) (lf 891790798793261070) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 1126034055449444460) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824421) (lf 7896107283534492270646) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039078920) (lf 1107983375673507890) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16846282987) (lf 7748371183765775745046) (lf 16846282987) (lf 16846282987)) (lf 3490145))))) (node (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 9150503894947532996662) (lf 12416524455) (lf 12416524455)) (node (lf 14027399305) (lf 111061479538756) (lf 14027399305) (lf 14027399305)) (node (lf 1925323) (lf 9224110709665224228886) (lf 1925323) (lf 1925323))) (node (node (lf 95118293082253) (lf 7379409277394614468624) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686313) (lf 9372026966613175435342) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 639585921125171208) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 9002902910864219226148) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 46732801187861) (lf 9372026936926361485336) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 141296640294924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 891789696731480076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243728959) (lf 9224281861844227407922) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 10478164998020239958036) (lf 9372026945722454507560) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4228243487) (lf 1157536164975558678) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 1071934784022609934) (lf 14967070879) (lf 14967070879)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 15704998060) (lf 9298140897932261146678) (lf 15704998060) (lf 15704998060)) (node (lf 51132458688581) (lf 1157540566243360838) (lf 51132458688581) (lf 51132458688581)) (node (lf 140203907735759) (lf 82470620397590) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5301739535) (lf 9150404794865009737744) (lf 5301739535) (lf 5301739535)) (node (lf 1089971177462849682) (lf 9372063014101892137072) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 133605361377491) (lf 747672312182259720) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310192311) (lf 1107975676206350372) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118207768879239) (lf 7379517370382741323804) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 88520216051726) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 1125976880844734476) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 111057922768964) (lf 1056893) (lf 1056893))) (node (node (lf 14966579343) (lf 9372080991117006307372) (lf 14966579343) (lf 14966579343)) (node (lf 96718788214909369626001440) (lf 1157533966891794468) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826977) (lf 90167201529876) (lf 1826977) (lf 1826977)) (lf 3195187))) (node (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (node (lf 61027123585063) (lf 9298122885732774887482) (lf 61027123585063) (lf 61027123585063)) (node (lf 43435743043599) (lf 1126010968322555978) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188794928) (lf 1125982378402873366) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113811198697607) (lf 6715317487938654404632) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702859460787) (lf 747686057956655112) (lf 134702859460787) (lf 134702859460787)) (node (lf 120960776315090) (lf 1107960283043561480) (lf 120960776315090) (lf 120960776315090)) (node (lf 16712114361) (lf 7748524314949199642662) (lf 16712114361) (lf 16712114361))) (node (node (lf 31337759301653) (lf 7379454321087469649950) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564859) (lf 1125988427059118094) (lf 1564859) (lf 1564859)) (node (lf 16846119123) (lf 6567779558648170446862) (lf 16846119123) (lf 16846119123)) (node (lf 3547567) (lf 1126034055449444420) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 9371909855430677545006) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 891803996489564198) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990851) (lf 1125997771565187092) (lf 1990851) (lf 1990851)) (lf 3178821))) (node (node (node (lf 7379454317793767399558) (lf 963883583041880142) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458746023) (lf 9150666036628746534988) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297862) (lf 137449758998636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389599349) (lf 8781451909986754379812) (lf 8389599349) (lf 8389599349))) (node (node (lf 79724190736521) (lf 7896017195049270280216) (lf 79724190736521) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 725157614727577612) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 738667309266403340) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372081034555501002938) (lf 909824986230325298) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 12550660253) (lf 7896134291938117009438) (lf 12550660253) (lf 12550660253)) (node (lf 12685107381) (lf 141303216979988) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 9002812826777043746830) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 1126010965705195594) (lf 3277079) (lf 3277079))) (node (node (lf 819750800968704134) (lf 9150512901047276126260) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118210990497927) (lf 1157533967831318578) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 1098993765584617492) (lf 16577781927) (lf 16577781927)) (lf 3227987)))) (node (node (node (node (lf 106662426886276) (lf 3457393) (lf 106662426886276) (lf 106662426886276)) (node (lf 101716168319113) (lf 8043708257722201391158) (lf 101716168319113) (lf 101716168319113)) (node (lf 6107537483) (lf 17247862852) (lf 6107537483) (lf 6107537483)) (node (lf 62129722466349) (lf 747680008763654166) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093893) (lf 6420223621556246741008) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686377) (lf 9298140914424935563348) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 675614715459846152) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 909817291930681380) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30238650343447) (lf 7895918118056491204636) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 1157560353560641548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 1071933684510654476) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634747998) (lf 9076743938051301589042) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14832345229) (lf 7527091331768779194412) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 141297311383574) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 9076897040647423164430) (lf 17114587343) (lf 17114587343)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672459788) (lf 9372026953419035902006) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928551710733) (lf 1098987171535028294) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452463) (lf 7748524306153106620438) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3154370575) (lf 7822320286348798918672) (lf 3154370575) (lf 3154370575)) (node (lf 31339638579237) (lf 141301337702433) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929206032956583854226) (lf 801715507710803976) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150697582724241866934) (lf 9224471005331995918372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782145171) (lf 7527172387765978988572) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622809) (lf 909815644944941070) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 78072573493262) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 1126010965704917060) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 7896026214343152943150) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 141298250907684) (lf 1564833) (lf 1564833)) (node (lf 1810593) (lf 1125990074983677972) (lf 1810593) (lf 1810593)) (lf 3326259))) (node (node (node (lf 110510650499205) (lf 878300893987373086) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702695) (lf 9371864833728054919240) (lf 11879702695) (lf 11879702695)) (node (lf 131405666967755) (lf 1157555960211685458) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 7453232293481722200100) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837190414786694) (lf 6641539518842936737816) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 846777897163571364) (lf 891801246032773128) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134155184308437) (lf 738667307118788620) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827377979483) (lf 909818391442309158) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210760) (lf 6715425577628246376478) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845856947) (lf 141298250317844) (lf 16845856947) (lf 16845856947)) (node (lf 6241869909) (lf 7748371179367729233934) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 9002920943954426413126) (lf 3293449) (lf 3293449))) (node (node (lf 98967590600869) (lf 9372080992216517935150) (lf 98967590600869) (lf 98967590600869)) (node (lf 46734412161093) (lf 945847192018108454) (lf 46734412161093) (lf 46734412161093)) (node (lf 892965) (lf 7248314388) (lf 892965) (lf 892965)) (lf 3211591))) (node (node (node (lf 614415) (lf 963886881576763476) (lf 614415) (lf 614415)) (node (lf 3288719405) (lf 9372062994310682837068) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125265038) (lf 1157562559160598638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131061) (lf 891802890871013412) (lf 8121131061) (lf 8121131061))) (node (node (lf 7674638256168252850316) (lf 7822239225953552613400) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 1157507577001721868) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068499) (lf 738667311950757900) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 1098976173398458418) (lf 2072701) (lf 2072701))) (node (node (lf 14698373277) (lf 9371909846634584522782) (lf 14698373277) (lf 14698373277)) (node (lf 12685058221) (lf 141304022384660) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 945833992576860174) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 1071972167417954386) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981531652230) (lf 9298122882434240004148) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486430125394151096454) (lf 1157540564901183538) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16174882985) (lf 135247849947156) (lf 16174882985) (lf 16174882985)) (lf 3391829)))) (node (node (node (node (lf 90169349832837) (lf 3211639) (lf 90169349832837) (lf 90169349832837)) (node (lf 12416524425) (lf 9371873831031705026614) (lf 12416524425) (lf 12416524425)) (node (lf 129207314800843) (lf 141303619682372) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574767) (lf 7305712376390724501526) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918820095555379332) (lf 7895990169053459496976) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 168228903354419) (lf 9371927891819419615318) (lf 168228903354419) (lf 168228903354419)) (node (lf 50033618231379) (lf 7453223270889304653832) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684412239320891446) (lf 9224281854147646013476) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1252030385236410391) (lf 7379481341585722294300) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639541) (lf 725162012908371982) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 891789699281633292) (lf 14564384981) (lf 14564384981)) (node (lf 140204310257855) (lf 1125997771565662258) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 52228882882575) (lf 9371864818334892130348) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292319) (lf 1107974029086474262) (lf 12819292319) (lf 12819292319)) (node (lf 778329) (lf 82470620020756) (lf 778329) (lf 778329)) (lf 3457321))) (node (node (node (lf 40134926082057) (lf 3244411) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992677) (lf 8043699252721969889338) (lf 12684992677) (lf 12684992677)) (node (lf 120960239378634) (lf 1157562556476244038) (lf 120960239378634) (lf 120960239378634)) (node (lf 9372026984762366017710) (lf 9076707893861119770646) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 87420906365063) (lf 8043708236831480463376) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412517) (lf 725156514947497992) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 1071931485487398920) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 891803990382641190) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6715326495144419672198) (lf 8043699236229295472668) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414197357364871227) (lf 88520216379406) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14832853195) (lf 6567716508253387145230) (lf 14832853195) (lf 14832853195)) (node (lf 3219847) (lf 1108000964973576260) (lf 3219847) (lf 3219847))) (node (node (lf 1319071) (lf 9298077843139431333934) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 1157559255659610148) (lf 1548449) (lf 1548449)) (node (lf 2105553) (lf 1098969576328445972) (lf 2105553) (lf 2105553)) (lf 3359035))) (node (node (node (lf 92919001391241) (lf 981891933230809140) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403519221927) (lf 7896161338824648720460) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439695047) (lf 1157560358258262098) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846348531) (lf 9002758795676143108132) (lf 16846348531) (lf 16846348531))) (node (node (lf 9346855575561) (lf 7379454317788934766616) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675319574692) (lf 141296371859464) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003847) (lf 76973061865484) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702429936701104218) (lf 9076743931454231822374) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 119309428007063) (lf 7600878300367170224158) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094124077) (lf 10805084180) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 9076536752677232869390) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 1107994367904022598) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 9297978767246163886132) (lf 1368103) (lf 1368103)) (node (lf 1459212463857270853) (lf 1157555957258895398) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1958119) (lf 137447141310484) (lf 1958119) (lf 1958119)) (lf 3342663))) (node (node (node (lf 5167620109) (lf 1144046259834699888) (lf 5167620109) (lf 5167620109)) (node (lf 7583703085) (lf 9150548944137946316878) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 6051162634893771505672) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 1071946878650187812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 7822338305145354944536) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322675) (lf 801729253753634828) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804653068487) (lf 9224110704167666089996) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245789) (lf 891810590002561074) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373267) (lf 7822203205952626606120) (lf 14698373267) (lf 14698373267)) (node (lf 16980091053) (lf 1157516373765963798) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 1107963581578117134) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 1099009158747635820) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174537) (lf 9372080995515052818484) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 1157555958064201778) (lf 48933166964805) (lf 48933166964805)) (node (lf 131956832010408) (lf 738672806824542230) (lf 131956832010408) (lf 131956832010408)) (lf 3408225)))) (node (node (node (node (lf 13355786375) (lf 3309943) (lf 13355786375) (lf 13355786375)) (node (lf 15772115117) (lf 9150548930943806783542) (lf 15772115117) (lf 15772115117)) (node (lf 1053962173398212802) (lf 141304022384708) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1648386740299874350) (lf 9224173760060007530518) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7527046286980976582788) (lf 7527091316375616405520) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 102816485367955) (lf 9372081014206750490710) (lf 102816485367955) (lf 102816485367955)) (node (lf 185823505596499) (lf 9002749773083725561864) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775308983) (lf 9076743930354720194596) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 87421443301523) (lf 7527082315773431414812) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639145) (lf 747686058359308302) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 945832894810177548) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 1098987168514752580) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86441664369572614550765582) (lf 8855419034664868462636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 801730904430362660) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 90164517175316) (lf 1827037) (lf 1827037)) (lf 3391789))) (node (node (node (lf 1188989886728962057) (lf 3441021) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103915460010125) (lf 8043708259921224646714) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960239378572) (lf 141300801044554) (lf 120960239378572) (lf 120960239378572)) (node (lf 9372022478413690945710) (lf 9076743922658138800150) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113810124972175) (lf 9150666003643397701648) (lf 113810124972175) (lf 113810124972175)) (node (lf 93091568025198314593222676) (lf 141296371138568) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 909801898767892488) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775554745) (lf 1071947978161815590) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7896026205551489900678) (lf 9372026939125384740892) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16845873339) (lf 1098966829294845966) (lf 16845873339) (lf 16845873339)) (node (lf 14967070923) (lf 675618016679084046) (lf 14967070923) (lf 14967070923)) (node (lf 3416479) (lf 135247849947204) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 9150512897748741242926) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 801732003941990438) (lf 2105529) (lf 2105529)) (node (lf 1990887) (lf 909824986230177812) (lf 1990887) (lf 1990887)) (lf 3440961))) (node (node (node (lf 6198790635083801870468) (lf 963877534855512118) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819226767) (lf 9371900864724097204300) (lf 12819226767) (lf 12819226767)) (node (lf 131405532717199) (lf 134151224066156) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 7305712384087305895972) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907356971112272592904) (lf 6715425574329711493144) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 30239992635415) (lf 1107974028146950152) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 675616917167456268) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578791611) (lf 1125991174495895590) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 972878685320454294) (lf 7896107270340352737310) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107765) (lf 141300532297748) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 9002758783581515202574) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 945866979670638666) (lf 3178773) (lf 3178773))) (node (node (lf 161631833538599) (lf 7822338320538517733428) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167279687) (lf 1157562554328760358) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577847527) (lf 111057922768916) (lf 16577847527) (lf 16577847527)) (lf 3195211))) (node (node (node (lf 42334217805837) (lf 7895891089861657165840) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 9150566958536455831630) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 630578721870413832) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 7453376408669798318116) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161436819) (lf 7896134288639582126104) (lf 14161436819) (lf 14161436819)) (node (lf 105015642742935) (lf 909815644810723340) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 801717704049704972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609204125884) (lf 909824988512075826) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 119859250954386) (lf 9371765736944066543656) (lf 119859250954386) (lf 119859250954386)) (node (lf 4228341791) (lf 141297311055894) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 7748542316153569624078) (lf 8523603999) (lf 8523603999)) (lf 3408159)) (node (node (lf 101716168335525) (lf 9371846809433940754486) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399367) (lf 1157560356110778418) (lf 14027399367) (lf 14027399367)) (node (lf 16040943819) (lf 738672809508896790) (lf 16040943819) (lf 16040943819)) (lf 3514795))))) (node (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 11342766217) (lf 9298077847537477845046) (lf 11342766217) (lf 11342766217)) (node (lf 14564270217) (lf 141300800766020) (lf 14564270217) (lf 14564270217)) (node (lf 8389533805) (lf 747680006079299606) (lf 8389533805) (lf 8389533805))) (node (node (lf 112710479126669) (lf 7526983229984559317008) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 9372062995410194464846) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 74771354255368) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 9076689887159191650340) (lf 2023543) (lf 2023543))) (node (node (lf 1243039680132481045) (lf 9372080980121890029592) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9076653869361651925158) (lf 1071945231396356108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 909804095509397516) (lf 5973401685) (lf 5973401685)) (node (lf 69827243663455) (lf 945853785531105330) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10478164998020239958028) (lf 9372080988917983051816) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341871) (lf 945844442500841494) (lf 8523341871) (lf 8523341871)) (node (lf 14967038159) (lf 1098956382189486094) (lf 14967038159) (lf 14967038159)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 15704998062) (lf 9371927874227233570870) (lf 15704998062) (lf 15704998062)) (node (lf 59928551710789) (lf 108862456561734) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735727) (lf 1098960780235669526) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 25840603766799) (lf 9371765723749927010320) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089973376486105234) (lf 9372081028500401651824) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8929206034056162730178) (lf 9224119709167897591816) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9372063017957968363734) (lf 1125990074984267812) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118209782161559) (lf 7527091322972686172188) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622837) (lf 141296774184974) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 738668406630416398) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 1071967769371164740) (lf 1056889) (lf 1056889))) (node (node (lf 105014031999119) (lf 7379508373079091216430) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 909817295487451172) (lf 1564861) (lf 1564861)) (node (lf 1810649) (lf 1071946878649925652) (lf 1810649) (lf 1810649)) (lf 3227955))) (node (node (node (lf 110512261111943) (lf 878300893584719896) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026049777679) (lf 9371909862027747311674) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 1157562556744679498) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194321) (lf 6567788577942053109796) (lf 16175194321) (lf 16175194321))) (node (node (lf 113811198828687) (lf 7379400274593406222360) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702322573477) (lf 801729253485199368) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854716114) (lf 6051171644292049518604) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16711884985) (lf 891803992932794406) (lf 16711884985) (lf 16711884985))) (node (node (lf 48929945346069) (lf 7822176178857304195102) (lf 48929945346069) (lf 48929945346069)) (node (lf 16845889723) (lf 1157562552718147598) (lf 16845889723) (lf 16845889723)) (node (lf 16846119115) (lf 738668408778031118) (lf 16846119115) (lf 16846119115)) (node (lf 3383707) (lf 7748542346939895201862) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552453) (lf 9372026949020989390894) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 1157533967026012198) (lf 1630403) (lf 1630403)) (node (lf 133056612319426) (lf 108856349327380) (lf 133056612319426) (lf 133056612319426)) (lf 3195205))) (node (node (node (lf 7379454317793767399556) (lf 981897981551394894) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384938639) (lf 9298239989218691383372) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 141304022384748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 9002812838871671652388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059465) (lf 9297969744653746339864) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 88520081440780) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 7305649320498383061004) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372081034554964132026) (lf 945853783786160178) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14698143901) (lf 9150512888952648220702) (lf 14698143901) (lf 14698143901)) (node (lf 12685107373) (lf 134151224066068) (lf 12685107373) (lf 12685107373)) (node (lf 16980353237) (lf 9076599803072016171022) (lf 16980353237) (lf 16980353237)) (node (lf 3293463) (lf 9003083075740035301450) (lf 3293463) (lf 3293463))) (node (node (lf 1035927981531660455) (lf 9298086853637220974644) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118211393151111) (lf 909824992068845618) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 1108000964973576212) (lf 15503777959) (lf 15503777959)) (lf 3277139)))) (node (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 12416524453) (lf 8855364996966898057270) (lf 12416524453) (lf 12416524453)) (node (lf 1486237360290627659) (lf 130852689133636) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68726792233005) (lf 8781397859094644441110) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 7822176171160722800656) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686353) (lf 9372026969911710318676) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 6567779555349635563528) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 8781559996377811468324) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836387863) (lf 7379454319987958022172) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 1157562552583929868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 1098955282677530636) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 1071954575231909938) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14832607389) (lf 9371765739143089799212) (lf 14832607389) (lf 14832607389)) (node (lf 12819325087) (lf 1157555956185153558) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 738672804676943892) (lf 14966972575) (lf 14966972575)) (lf 3326247))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 9298276005921082507318) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 1157559257941311558) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407143362735) (lf 891795196839772182) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 5301854223) (lf 7896107262643771342864) (lf 5301854223) (lf 5301854223)) (node (lf 31339638579221) (lf 17247862817) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 891787497708224520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372063017957162926262) (lf 9224480012531250675748) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100615985488007) (lf 7822320292945868685340) (lf 100615985488007) (lf 100615985488007)) (node (lf 9150418326558640242840) (lf 1157536164438687758) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765696389844770185298) (lf 1071934784021889038) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105593) (lf 115455969345604) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 9150404811357684154414) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 1071946882073083940) (lf 2105535) (lf 2105535)) (node (lf 1777873) (lf 91264028819476) (lf 1777873) (lf 1777873)) (lf 3391797))) (node (node (node (lf 92919001325701) (lf 878301994975412276) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702671) (lf 9372026963314640552008) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300559) (lf 1098993768604794962) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 7748380198661611896868) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837191354318991) (lf 7379409281792660979736) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9002857885867424759972) (lf 1157533965012746248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 747674506507747340) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 945847188461338662) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107194376) (lf 7379508364282998194206) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845856947) (lf 91270269943828) (lf 16845856947) (lf 16845856947)) (node (lf 6241869901) (lf 738668411462385678) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 9076707920249398837318) (lf 3326217) (lf 3326217))) (node (node (lf 94569275629700) (lf 7527091336166825705524) (lf 94569275629700) (lf 94569275629700)) (node (lf 5167980613) (lf 1157540564095877158) (lf 5167980613) (lf 5167980613)) (node (lf 958533) (lf 130849266237460) (lf 958533) (lf 958533)) (lf 3227975))) (node (node (node (lf 1155085) (lf 1117009268907638868) (lf 1155085) (lf 1155085)) (node (lf 3288719401) (lf 9372081008709192351820) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 1157560360539963508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 909817289648930852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850312) (lf 9371765728147973521432) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669479) (lf 738678858970333196) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 8781388846397831544844) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 1107983372787417138) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550660243) (lf 9150666011339979096094) (lf 12550660243) (lf 12550660243)) (node (lf 12685058205) (lf 738678859641421846) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 78072573886478) (lf 16980353181) (lf 16980353181)) (node (lf 3473689) (lf 1098993765584830546) (lf 3473689) (lf 3473689))) (node (node (lf 1384489) (lf 9298140896832749518900) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 97867340283954) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711753897) (lf 137447141638164) (lf 16711753897) (lf 16711753897)) (lf 3359067)))) (node (node (node (node (lf 9597689991) (lf 3228023) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 7896161326730020814902) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 981897982156300482) (lf 135250735710276) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856700463) (lf 7453286328980669349910) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828891648401540) (lf 9371729694952907980816) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 168229171789875) (lf 9150666042126304673878) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157846528083) (lf 7748371176069194350600) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537855774774) (lf 945846088949710884) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1252047977422454807) (lf 7895990175650529263644) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639529) (lf 1157507577135939598) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 7748542315054057996300) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099734106334) (lf 909835981346619460) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960966121102950414) (lf 8043708252224643252268) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 17114325175) (lf 1157560354231730198) (lf 17114325175) (lf 17114325175)) (node (lf 761937) (lf 1098960780235292692) (lf 761937) (lf 761937)) (lf 3506473))) (node (node (node (lf 1188972293469110281) (lf 3375485) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11611185293) (lf 9298077849736501100602) (lf 11611185293) (lf 11611185293)) (node (lf 114362968260748) (lf 945866983227408458) (lf 114362968260748) (lf 114362968260748)) (node (lf 8855513644349823500462) (lf 9224281846451064619030) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96216999387271) (lf 9150512881256066826256) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412501) (lf 1157502079175065608) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 1098953083654275080) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259286072) (lf 909818389160558630) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7895918115861830975622) (lf 9298077833243826683932) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107379) (lf 141296774512654) (lf 12685107379) (lf 12685107379)) (node (lf 16846135515) (lf 675618013994729486) (lf 16846135515) (lf 16846135515)) (node (lf 3252619) (lf 1126015363751493700) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 9371864819434403758126) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 1157560355171254308) (lf 2105533) (lf 2105533)) (node (lf 1712289) (lf 1107976775717404692) (lf 1712289) (lf 1712289)) (lf 3506491))) (node (node (node (lf 110511187435657) (lf 1116999922052169780) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226791) (lf 8043735291414593568844) (lf 12819226791) (lf 12819226791)) (node (lf 131405532717255) (lf 1157562557281550418) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 9076545771971115532324) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854093) (lf 7822176175558769311768) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098981675520925860) (lf 1157555955245629448) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 6051207673089068548108) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702428837122097210) (lf 1071947978162143270) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 119309428007049) (lf 7896026205547059920926) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124061) (lf 8657600532) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 9224110705267177717774) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 1126008766681940038) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348211239) (lf 9371765743541136310324) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1630279) (lf 1157559255793827878) (lf 1630279) (lf 1630279)) (node (lf 2023655) (lf 945864778902454292) (lf 2023655) (lf 2023655)) (lf 3375433))) (node (node (node (lf 24740957921293) (lf 1144052856904466556) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288670225) (lf 9298122896727891165262) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 6124949611188743929864) (lf 7583965261) (lf 7583965261)) (node (lf 7852433461) (lf 1098968476817063972) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 8855355973274968883224) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 88520081833996) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 747674508521160716) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609606975676) (lf 9002902918560800620594) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 102265185861778) (lf 7379508369780556333096) (lf 102265185861778) (lf 102265185861778)) (node (lf 16980091037) (lf 801729254424723478) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 1125977980356034574) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 1108016358136594540) (lf 3440925) (lf 3440925))) (node (node (lf 10920724719606218145800) (lf 8043618185729653817398) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 40136939708425) (lf 1098976176418750514) (lf 40136939708425) (lf 40136939708425)) (node (lf 136354878521512) (lf 7305649325995941199894) (lf 136354878521512) (lf 136354878521512)) (lf 3440993)))) (node (node (node (node (lf 10134610055) (lf 3342711) (lf 10134610055) (lf 10134610055)) (node (lf 15772115119) (lf 9298122883533751631926) (lf 15772115119) (lf 15772115119)) (node (lf 1679437) (lf 909835987185123398) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 891795194289618966) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 7600878292670588829712) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 9298239996915272777818) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953392339) (lf 9076536749378697986056) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310421719) (lf 9224317882944665042980) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615582834835) (lf 7822230220953321111580) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 1157516373229092878) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 1071933684510982156) (lf 16711885013) (lf 16711885013)) (node (lf 9445881518900173848766) (lf 1107994367903711300) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10671546511) (lf 9298140892434703007788) (lf 10671546511) (lf 10671546511)) (node (lf 9371806279240076607646) (lf 90170758561828) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827033) (lf 891802890870751252) (lf 1827033) (lf 1827033)) (lf 3457325))) (node (node (node (lf 92918464454791) (lf 3473789) (lf 92918464454791) (lf 92918464454791)) (node (lf 846773498580074636) (lf 9298086856935755857978) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 1157555959674814538) (lf 1695823) (lf 1695823)) (node (lf 62129856946257) (lf 1071939182069121046) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113811198713999) (lf 9372026932528314974224) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973740197) (lf 725162012505718792) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 9076707886164538376200) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130777) (lf 1098969576328691750) (lf 16712130777) (lf 16712130777))) (node (node (lf 7896026205551422750854) (lf 9372080982320913285148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16845873339) (lf 1157559254183215118) (lf 16845873339) (lf 16845873339)) (node (lf 16846151899) (lf 9002686725987477143566) (lf 16846151899) (lf 16846151899)) (node (lf 3449251) (lf 137447141638212) (lf 3449251) (lf 3449251))) (node (node (lf 3020234789) (lf 9298086850338686091310) (lf 3020234789) (lf 3020234789)) (node (lf 1450145) (lf 1157522971909570598) (lf 1450145) (lf 1450145)) (node (lf 1892547) (lf 945853783786012692) (lf 1892547) (lf 1892547)) (lf 3473729))) (node (node (node (lf 7379382255801213173892) (lf 981891933365026870) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583343) (lf 9298122895628379537484) (lf 16040583343) (lf 16040583343)) (node (lf 122609439662223) (lf 141303619682412) (lf 122609439662223) (lf 122609439662223)) (node (lf 16309182643) (lf 7453286336677250744356) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 7379508360984463310872) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 1157560353292206088) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 9002686724887965515788) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578660539) (lf 9224471006431507546150) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7969822190145161576584) (lf 7822338308443889827870) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 111061479538708) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 801718803561332750) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 1071967769371443274) (lf 3293461) (lf 3293461))) (node (node (lf 100617059377319) (lf 8855355988668131672116) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167328839) (lf 97867339956274) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040911047) (lf 1107996566926999572) (lf 16040911047) (lf 16040911047)) (lf 3244363))) (node (node (node (lf 86321394720901) (lf 7379400270195359711248) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702697) (lf 9298140911126400680014) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 6051171642093026263048) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 7748524313849688014884) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 29139004497941) (lf 8855401009271242670104) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 945844441829752844) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 801717706734059532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 8781560004074392862770) (lf 2089087) (lf 2089087))) (node (node (lf 119859250970770) (lf 7822320299542938452008) (lf 119859250970770) (lf 119859250970770)) (node (lf 8523341883) (lf 891801246972297238) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 909805197302775822) (lf 14967070935) (lf 14967070935)) (lf 3490079)) (node (node (lf 92919941079177) (lf 7822338321638029361206) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270279) (lf 1157562555134066738) (lf 14564270279) (lf 14564270279)) (node (lf 1958123) (lf 8781388851895389683734) (lf 1958123) (lf 1958123)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p33850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac43085b50b6216ac1e183bd0962417c606843507aa1f143e387330e6a1e143a5803b16c6058426288ef0ca2050c2e38b8d082641a201dc64107e61cac011802907c600ec59b8bd3142a02ac0eb508b8e561cbc518872d146616c42d586630cce133450c50878c8200b43958731145a1cb451985b50b6216ac305909f131e421c453843d00de024449590931432422c84d8752a1171904016872b0e5e28c42d883c3077a144c84547538e5a1cac51983630ab206cc3978a310e421d4a849c72d0e5628cc1b1855903661cbc51887210cce143c3a9c6b92142208a320c72b0e6228b43968a330b6a16ac320860b0c12263c504843d00de022404888a7125606cc13d855906c6424c3a990a18e7a1dd40c35011a12e40440ae509f8e561cbc51885b107860ef418c90a12115426680f823ea12701bc04488a70366424a320c72b0e5e28c43988a2d0e5a28cc3908ad508064264320880b0e7e2094850909f1432199c28786b8a13f1cac3978a3115aa42842018731145a4264320880b0e7e1e4c606909f0a2623bc02d897d0ba607e2850c317063225f402d88eea13f2b54201872b0e6228b484c864110161cfc412872f14621c842d885ab213b1ae484dc663099919063958731145a1c842da85ab0b461914320847708e611f43088a09142a229c21e80e508d9426613c827b12fa016445350978b620f0c1de8160a12b09ec849c47d01c5424613d847d0c89423e1ae86f2a11b0d8c2ac86b90de6208c41d8838a117058447750878b6a0f0c1e09086a1133ef42f95087811203c2842c0530019420e2ac8363030d407e0e285f28c77407c41146398c7616ec31c50818b620f0c1de815d0032058283fc5ab07860edc0c8507d86960a82836c65b20d941ee32e834f01f20aa283ccc35088631b27d4c6531f5141de2ee8632a0eb0d3c0bb50738bbe0fc2838c19f02f141be3c28749905e1d22836c72d0e56151437050018f1e40041ee506b85ba2752834c4f107e1419e01383f0a0cb03ec00650638a5a126a830c285038a085a1f8c3c707e1417e243840882d305a4006505d8cb20c12820c59b208212f282dc3cb09f9416639e87af0579415e41286b6a0ab06dc1b4838b0789414e32785c6969b14742634af995ee2be41e24b4b969a2d2c1e250518bfe18d2827c5db03d940b6355902d0d52171432b800d07ca13f2826c64d0d51412e1e383e300194126101830c8d571aac2de86aea08f196415350458b8a00327e3c6550d4d1d8e7e38762a0871cfc412422d874a08b43dd883b0f3941063fa903f90761fb23fdc7430ff6166a81ec8330ec540ee41d87ae95e30af41d287af10761eea577caf115de0f125dccbb917760f123d8c1b9205e16c41e2477783120af43bb88270f6140e632a85c6a06f193c7e95035838a0db416750338bce171a5a8c36d050a0f120acc1b902b12d3e5a78b51078940c62ed85c69fd73fac3b1502f8372057a816c5bf0bca178c015800c8e771cec0ec502b9fd61e1a814c6050b8d409e2ff85c6a04717fc81150258792181420e50238bba171a810c60320411ed642187b4a0430d3411343e9878e0fa280fc83b0ee91efe1d2880d101e1efa80ec83b1011406e3f28835903220d280cc2370125405e32c85c6a02b1e2c3b2c8030ec92a0e398872d0e562a2430a8a82a0271cc4396872b139a271c30489b6a02316d42d58019001a003c21e500f8b6a0f0c1e0808901d93f0e32b8fc2a01b19741a686e2a0171fcc3e9473b8f1e127439d87eaa013005c06550078f061e12802c73b0f1d400e3c783df20031cec3ea49d593aa07727dcc2df1f723fa27ffc7310e5e17c42f983f303de0f6c0ec8ffd8fa61fcc3c64ffb8baa17c27fcc3cb1fe93fde7f683de9feb17542e34ff38e621cac2ea86329fe313547f7c3df093a3fb63e68feb90661f8a3efc8190fbd3fa616f82989fcf19742e34fe59762173462d4fe39f4a1f823aec82f0eb9283e30c8615141d3f862de872f0e5a3f8424e849b096219f42eb8c6f09aa17646174fe18b7a1cbc39687e90e721eac14c829705be0aac33f85d718dd3f7e16f84d51fa13f7633486671fb70a5c7e7849a9fb31fcc3f447e790061f9a7ebc7310e5e1cac5188a290c2628427eac1ef03b53f4e30185c69fa3127414c8fcf8fd21fcc3d54fcd848e07727e5cc6f096630627e4c2df1f693f1e41987a49f8b31ac2218c329f871cbc39583bd075e1a9c35484f306093f060ed89d58f0e1cd43d2829893a7040c5b449cf8e621cb44e789d30c1227527dfc5c917253ef6398872f0b6a16c42ec84090bf13eee2d885ab09993ee60ee8f810f493ede14a87a50e6a1e1c0ed4fb585ba2e5a7d9c7a30f0720bc3c14fb18e5e1cb41de83b7059a19fa3d4c8030f513ebe02080ee9f5b039400b80cc93971a3c4e54fab8d1a2a1a7d4c72f0e5a0b1c33f4fa7804600323eecf910fb93e9641787c49f47172c6084fa18e5e1cac27786a69f3f01440b04c078b96301a7cec5c918dd3e167c28c689f1f3e3c6174f9b81ea3e6600f800c9f2f005c0064f958b963e4e2e68ba09f2320cc3e64f8f8b9230a24d4c72f0e5a26a44de8669137d3e36540861514f53e2e35382fb09f93e262e185c11f0f13c42574f858b92316a54fc60d0c1e2a7a7c1c3dd07e617c27c0c8330f0d3dfe22183de9efb1cc4395825b0c69) (ReplayFast.packedGroup 6 0x318c1de83af12f9258e60c8427188524e647d8609154a1a3454c48fb8e5e1cb43958aa90d1a2a72459c60d1349229e4e6861715111ebe398872b0f5d218e1e083bd076e0ebc00d80250f6121865fe8fb517b520fe398872f0bf11ebe304860f13451e7e398872f0b6a16c41e083bd042e10242ed85f08f3b0ef41d780f306111e6e33489d2832f1cc43958a690e5a29bc30381970eef1e445d642498e621cbc2ed821b840e17ca04ec21b032e1cc43958a690e5a29bc1db83c1047e265412488b3013a41fc49c42bb85ba00ea124c72b0782086c43185b5078603c40768017001a1cac3988a690e5a29bc1db83c1032e08fc4ca860b175a0ef45b180f904922fc210dc1970e561cb4537873114d21cbc2d583c307820edc10d82bb047e26543058b0515aa064449c80771166012c02685f88577086c0cb872f0e5629b43968a6f0e6229a439085b107860ef4037800f114e2b5455581610c1623ec4ca85130632020435c88b3105a09ec23e80e30e8a1d6a10dc1970e5e1cac536872d14de1cc453487210b620f0c1de83b7005a1ddc0b088fb0a260c6410d88b3010201fc4ca89390c162d8c84680ff0cc6218210dc72f0e5629b41e183bd005a16c43bb816111f60c6428981b100de0f040cb82bb1302085c2ed872d14de1cc4534827b08fa1e6c4ca808b12720d8c10d89e30b26087633480ff16d1086e1db81970e56218c3978a6d0e420ef416682d70cc6194c35c85c7104a086c10e873f136e28e43de837b07491e6e390860b045e1e462e98c0c8eef00b41de83c1032e1cac15d8981042e00043968a6f0e6229a42da83c3076e08fc07889951166182c582807701aa24e459b82590442059406442bb8e5e07bc01687312111092616682b313c5065e1248013032e073c11b8248832f092403781bd0e561cbc536872d14de1cc45348721032e29342888479045e26540e289e30cd20d7418a86b910461cf43d782bb0b26263c2f845938e5e1cb42d885ab0cfe1a1432884c4845f09d43058361045e191480e879c832f1cac0cb8059144e22ca0cbc24900261cac431872f14da1cb4537873114d216d42d885ab07860f041de83b7032e198c334866713c629740e289950c162b540b084c705a22d8c47d80fd0286025c0068b8d003e03ba0cbc249002601bc0de872f0e5629b43968a6f0b620f0c1de8a271166065c49c809b0ab20d8c0e289e3062a164c07f87908b2706bc3bb41978b6a0f041e180ef013e092403781bd0e561cb4537873114d21c842d883bd010a265413a860b06c22abc56a822f0f361e7c3a387410ef620fc0b08b630de623ec0a18593171a065c0cf8962944f034c1248013046e025a50cc721142b208c35c49d78bfe3df23cac5b507860f0402c80f084931cac2d583c3076e09244eb819112710926395872f14da1cb453786650e621cbc2f985d50e5629b44c083170bf227f40de872b0e5a29bc1db85ab0786064449c83630ab206bc2d883bd0f2a22cc124802d005e1e460b088fa84931cc43958a6908fa09e43968a6f0e420f041d781f90f221e4c39e873f10721d543de880b0de603841d28643013e092413590128f2b1cc43958a6904f21cbc53687210b6a0f0c1e080f1005a015c0fc88fb0f2a144c3a088290d71275e39589d713c61cb4537873114d216d41e183c1038a0724108899501e2027445949fd8e621cbc2ed82010be5275e397872b14da1cb45378731077a0ebc155866913ae317c7d4867f17e216f432685f318c608044bec97d17a5275e395872d14de1cc43038a68931f0a441de83af0bb6175c5eb8c6f12fb0c1c495c2df0075229e397872b14da1cb453783bd076e198c334886185ae278a41dc77510761daa404c3c1076e00340e5800f047d02760c082290c1601dc04e8b048f8f1cc439785f300b617c23e2c7310e5e2ed410885f88ea7004c00640bb8176273239ac7310e5e07142fc43cd81ee003201dc03b1f760f322abc211039d00ee3958731145a1cbc518803b13fa144423c872d1466218439085b107860ef43318735131e09d430583610c8a2024405873d0e7e20e441286f30d7215642a88557063224ac5138a0911de05ac80847358e5e1cb4398803b0be216f433f85db0bf2198c395886107820ef41db9061038a00b411f800f0e6a23bc32082cc8e6b01bc3958731145a1cbc518803b13fa144423c872106321ae4412873f0e6a06c43aa892b010a229c13d80e28e6b01bc3958731145a1cbc518803b13fa14443968a330e4242343a98609114e022450446418b620f0c1de815d210203d400643cd8e5a1cac519872f146228643338731145a00ec4fe85b50b560ef41db83cd141210f403783d318be182c4c780890122229c4959093062e0c5439a897c87a71cc4397872d0cfa16f42f843cd8c120f34606403b8e561cc4516872d146600ec50486090c8228641e98c0c8e6b275c399c1c505ad1906320802d0b6216d420487330e561cc4516872d146600ec50486090b560f0c1de8b6302c213144778143171a03dc278813a8e671cac3988a2d0e5a28cc01d8a090c12190401685a307860f041de83b7075e008c01383e503561ec45c68a2112b6043c477403b8c8200b4398872f2112421c8458c5f00761cac397872d143219f43288c4b181a12d45b1403ba10e17ac8458c5f03de107c320802d07e6)) (q (ReplayFast.packedGroup 6 0x19a4122874285b724f42ac80ff031220ec0a5424582161cb43958731154e0edc05a8875025600341de8013059a27cc1ae8245001e1cbc5529013120a0c6428981b10e4216d41e183c1033e03bc45f84a102962d4c5898abd0eda0b6c06c873f0f7a0e92250c7310e561cbc55280b510ea04ac00682450d1a2a641db83bd00260b344f99013120a1cb455385b10b5603fc081893d151e022c046816502ce1314250819714922a8437287af0da20a4c78a47438b262e4c56d814316d104ae395872f0e622a942d885a30e861a3454c812b01f613fa3a1c72b0e62404c48285b10b4603cc07d8b9709fe1d0a122cbfd0e621cac1de83b700260b345db8b6b056627ca06dc0b50e621cac43a824501b61e6e079800c85771cf450a40db848a02d439587312026241443a83bd076e036c0068a8505761e4c07c82d08f271cc4397872d0e5616c42d183bd075e3ea43c983050cfa00ec0888a99094613f451384fe85771cc4397872d0e5627cc3cd872d0e561cc4553872f154a19a415d4a858e561cc405a8875048a00343968aa70e5e2a9439c89f30cd22a1415dc0f905752a1680980db0e561cc448280b510ea091400687390e5e1cb43cdc67f0f271cc439585b10b460ef41d7864d0ca20c3427f908c8e87044454c4739877a0edc07c82cc88eb0ef41db82d6848b1cc439785b50b620f041de8013001e085c41f8409048717642f9422d899a0b5c06eca8f0f3627ca06dc72b0e620f041d780dd01b608b458b826b0bbe17fc319845700da2e12116c0b501ba404c116800f01ca100c02f422d816a0374398872b10ea1e4c0098237001a08b4112847508b205d4812422d8c0a11d206dc0dd16ea1cac3978731154a404c4828319036201bc3968aa70e42271c39b8b8f048e09141218b1701b61e4c0de823713460d8411647378e621cac2ef905088eb2e145c685b50b562df421a8427032d037605a872b0e5e1cc45529013120a0c6428981b10e5a2a9c43a87210b6216ac1de83b701ba00b4007814d001a1dc43a1882b0d72198c3338669151e27cc263829d81fa0b4206ec72b0e62168c1d783c301ba06ac4b88b1717022dd42da83c101de0a7445f824104d602a42ea8ffe81bb2dd45c08a85048203743c98013046e09840e78b8f03de07643c487371002186a06ec09f016a1cac3978731154a404c48283190a2606c4037802d001e03940a688bf00ba017c3b681ef07e61cfc0ec87550f1a037439c84750fa60f6a542c72b0e62271c14e80db813e1cac3978731154a404c48283190a2606c4037802d01ca053445f876d04e21cfc3aa80da853b2dd405a87310e5621d439783bd075e1e4c0098237001a088c0e98221053a16ec2e0830516f200ec3548fc88f272b045ba87310e560f041de821716e207c44c240b58e561cc443a8793007e008c00f80b701722a1431c80b517022e3c2218b850c0a088c0448418816b1cac39887932026241401f80b512e202e4542857b016e271c1c280230042007c04f872f154a0c6428981b10e42423c3438aaf0d6d00fe39787310b6a0f0c1e080ef008200fc2fc47938e561cc439783c1075e22fc3c98acf005a005c00c801d0036011c527847b203a271c7fd826aa03b1cac39885a3075e0f0c0d589710e5e2a9480989050632144c0d8806f0e4209c405380e3162e1d54847873f0d0e415a567c72b0e6222fc8098905203a428c5278031214a2b3c56bc7310e5e3fea567cabb159e1cc439585b50b4611b456b844915094296398872f003e0084560908f0bae17c2557c8210e8e2aba851c72b0e62404c48288bf203a42862d885b50811424e398872b07820ebc0f0826b211717fc319501d800e0004398872b0e5e168c1e183af004e008c0d589710bb2422c2f88a992096043c54280a9162d1e4e3958731117e001c0009013120a06c40378985005e09dc849883f0f261cfc3aa80e301b611d404f8a85209640723c9c277005e1cac3978731154a0c6428981b10e421db43c98825029a042c85081f70d6e0754343908ea143001c00087310e56168c1e183af2096008c5428abb035602a44b850938e561cc445f898504ee404c482802f0e5e2a9418c8513036201bc39080170032007400d90a101c61d5439f876d104a424c0a650a18e561cc439785b50b4611d4542846d213f17542f95093a11e1a1c35b508f8e621cac2d885a3077a0ebc281830d211b2a64088803aa1171cc439585b507860f041f3801d07ca2a140778a4f117e00c40548abaa10f0f942f8501d8e561cc42da83c1078603bc45f85b108f610245275013a10231bc0798fb50e621cac808c87500193ed62d883c3077a003c0b04f7d81e631be1e183bd0b62057256ac021001906261b181888eaf19a484742bb97f22f5c1de83af17260c1415d47418e821d5a557c77b03352aae421877a8cd71cb43958c5f0e5e2aa43358a9094db053c41d818894d31a5c52ec7a5102b20cc40a4a4d8e5e1cb4395864d0d4e1aa433f84cf05b20aac51cc49914633f3c14a49d38e5e1cac4e94a2d85c200ea49cc5b10b4613fc49c8860944f1cbc39585e30d51278e397872b077a0ebc18283070c9a178c4e9c4f90d4d26de3c589958f520a524c7c3c1076e025411f49398e621cbc3958938916730a462584d518c51ebe398872d0e561ebc4598aa69303174c5d6497d97e2) (ReplayFast.packedGroup 6 0x2a9c020810b06c615642d883c3077a048a06cc04102161cb43958731154e0d8c2ac872f154a16c41e183bd023a00b406c8a8f0247048c28781af0632040413bc14f1076061208ec7310e56047406c8a8e823b1cac3978731154a0f041d783b7077a010408587b1120a0c64289872d154e1c8433382bb02390366395873101b22a842a1819d8b6216ac26240d98a5203620ccc459087a105a06cc7310e5621d430280d9083506261888381074904ae1de83af060a179418441298082042c637412382ba241206ec49f0989010602080d9816a035e2da85ab0879010602080b50e621cac1e083b7032e08fc4d187af00fa2c12020c0b50b6a16ac21e80dd01b2004406b873d0b6216ac0cb81230252010407d84c48253035c39e80d9024600443958731016a21d42d885ab15da0064092c3cd09890106398872b10ea01e445f80410019048e0cb801110721cb43958731154e0d8c2ac872f154a1c8454786670a1e1bcc09187ed0eea15640d78189085e12f2091c7310e5621d4080890521023df400640dd81b2084441f40d98e621cac06b873d023a2a3c3ba80dd01b21cac39883c3077a16c40b0890501fe27cc2da83c1016a03c445f8a4f107e048c0e280771345037639587310b6a0f041e180b501e222fc3968aa70ab206bc2d580dc823b1cac39885b507820f0c05a80f1117e1dd43968aa70ab206bc2d5811d01bb03740c4411d8e621cac2d883c3077a040408e41238e561cc42da83c1078602d407888bf0b620ef455b8031023b058448240d993fa1cac39885b507820f0c05a80f1117e16c42d5840901b2037603c80db887a027206cc5b10b560f0c1de8aed004e058426284cd01ee13c47d489e30275035e3958731035e1cbc55287210b6216ac3b5882301ae241428983190296040484e8a8e81af16c41e183bd02ba02d4395872f0e6216d41e183c101ae22fc078805500ae17e206bc72b0e5e1cc455280d91532035c18b80db1309035e395873101ae27cc06c8a990e561cc439088230e5e2a9428485b107860ef41db816101ba004416b86630d71037684083bd0e561cbc3988aa50a1221d439083b7001a190406e82d10cc61ad206dc3c3077a16c40b090810e561cbc3988aa50a121fd43968aa70ab206bc43a872100b6013c527847b0b3615e44b8811d0019036639587310f761cb45538363035e1cbc552872102460484093812512e200ec1888383074a1cac398872f0b620f0c1de816101b2036c45f80550bf1036e398872b10ea09dc4c2804f00190366398872b00ae016c45f82771309035e3dd877d0ed61cb43958731154e0d8c0d780b50e5e2a9439085b507860f0418a80db120a04a42ca85090a222a645278c6f0246049c4b8803b07060e940ce809f01da22fc06c87310e5616c41de83a104ee035c4c2819d00b625c4091902e81b31cac398872f154a04a42888a4f0a122a642ca876b01b6241418a87bb0efa1cb45538363035e02d43908aed0246049c4b8803b07060e940ce827701b2261402d8ab682531cac398872f154a0c543968aa70cd2286208fc7210d710376395872f0e622a94090811f15321a3401d40db862a06bc28980ff029502d6396872b0e622a9c3978aa500de404c48281b10a260c6417289f301b60b6c06d812b0e561cc40948971016a404c48281b110ea05a406e800d149220dc0b5837d0e8e2a843bd857503310376396872b0e622a9c3978aa505ca27cc334835d025602d443a872102d20034524816b1542154436886f081b71cb439587310e5e0b94095812912e202d4809890510ea0ef41d7810b021e043454c803b01b60c24350800d01f619fc06e40db8e621cac8098905025225c40878a99021604ac06d80b510ea16c42d1835904da13fa1acc72f0e56179417c86590d510b9606d89fd0e721cac398812b016a4042138c4c504db03f40064245836229b2116c72f0e564132095c72b0e62404c48283bd076e004c0958593059a1cac3978731154a404c48280130256198c18c85130e42091435c88250e7e1ef441087470f66164c094897101b60754148826d007604341c182e482571cb43958731154e1cbc55285b10b560ef41db822c825302d4395873110ea04a407c800d0026404c482872d154e1cbc55285b10b560ef41db822d025604a432986630e561cbc3988aa52026241418c85130e42000c12286b91046209439e873f0eea1ef413682a90e561cc48098905036201bc3968aa702ca420c49e426d81b61cac3978731154a404c482831903621cb455387210536077c52489c706b20dec1d2827104da22fc04089a2848b003c398872f211104ae09486530e5e1cb433f4129816a1cc4395872d154e21d43978aa5077a0edc1d7812b048a0c24094800d00260b344f986690b2612865da8b6905662fe2122c0db016a1cac3989013120a21d42da85b1077a0edc2f28245001a004c00782cd0942195c7d084090f3e20fa250c72f0e5a16c42d580dd098a1a12122c72b0e621a1c3978aa52026241418c8513036201bc3968aa70e42058c07d893d01ba15641b18663030e18ec35a412b81b61cac3989013120a1cbc09585e50d52193432b80dd8e5a1cac3988aa70e5e2a942d885ab077a0edc16884c701b904ae01d80b50e561cbc3988aa5202624143968aa710ea0ef41db812b001a004c00782cd13e6))) (q (q (ReplayFast.packedGroup 6 0x38403c803114de417c52840db80821cac396805100f6230c13d87210e5e2aa43319081120e0c6428986b9104a209c405847d0c8618442da85a307820ebc06d8125004e0094236826b114d04ae30b89cc824b049406a8b1302862c5a092cae902862bb206dc72b0e5a014403d88c30176010423e83b70b560f0c0c8893f0e5e2aa43319081120e0c6439085130d7220ac3fe8771104a209c3fb81b10b460ebc55d8ab7157a05340c1810b0b3606ac0ca89728177010413d87210e5a1cac3978aa90cc6014484089070632144c35c8825104e202c23e86430c221d540d883c30b6a168c1e083af005a007400d8019002e03840d5846d04d625cc54480b3139901ee1e185b5078203c400b80ec80a3198c396872b0e5e2aa43988721078616c42d585a3077a0edc1d7807b005a092402880db080609d40c8893f035e049448383190a261ae4412882b104e1ff43aa8771029a042c05d87950be6175c281830d025502ee0d7802d00821cb439583c1076e230c02e827b08fa084405d41258e5a1cac2d583c300f6014439788770b620ef4092427580f60144396872b0e5e21dc1e185b10b560ef413a8907024b05743e385bd024a19f213ac06f00f600b4331872d0e561cbc55480410e4206c418c85130d722094413875504ea425446142758e5a1cac3978aa90a260c6403d802d0362198c39086b910561ff43b8814d0216036c2018731078616c42d183af01ca01640d585f312e6175c138c10f033b140c54e40db876e0ef403d87310e5e17e4108872d0be216f433f82cd07a61cac02888770b6216ac138405180f600b4331872d0e561cbc554887700821cc439083c30b560edc001800f0b26064449f81af00a229442fc84790a22013c025890711860c6413d86b9104a209c3aa80e300ee20244d240518e5a1cac1db85ab0786003c0c8893f035e004401686630e5e2aa4020872107820144026890711860c64289827b08fa1ae441288270eaa02ee0718077047e269203dc72d0e5e0f0c2da85b10b560f041de83b702c202ec0ce8593081201ec06d82750006004c16682170ca60bdc33e813b09e2131213ac72d0e5621dc3cd419d817616d42d8840904ea02ec396872b0e5e2aa433183c3077a16c40b0890706321c8428986b9104a209c3de87f7036201041e083b700f6036c0098593059a085c32983590cfa067425182db14660a6c0ef8a4b139a09cc1bd83a506ae0d5449f808b1349128e020872d0e561c841f0849f15122a8c23985710b36154c2a7893f011a29ba13ac0bb0e5a1cac3978aa90cc60f0c1de85b102c2241c18c87210a261ae44128827101621dc2d5873d01b6176431d83e1151209d4329867d098a128c0064275808211cc2c9872d0e5621dc39085b50b6216ac2d183bd076e0ebc1668201038a0c144d2822d04ea13fc32286510f5e171c5378605086918ee39e85d90e561cb41e183bd0b62058448388770e5e16ac31d865304e219f239ed0a101751ce6397872b0bae1a9a31dc63b0c9a1a9a31dc72d0e560ef41d7863a81771cb4395872f1552198c1e183bd0b62058448383190e42144c35c882b0ffa1dc441288270f7a1cc42d183c1075e29442fc85f10b7a175c2ec85db0cfe085c8308fa903922694183897d14661ebc53780bb0313140c16d40bb8e5a1cac519804104ea1cbc55489070a260c640d888770e420f0c2da85b10b460f04085814d0062230c07880ef010e003449f80f706be13ec0c480bb02791bce217843d14dd1ad618b8319130e016c483463b861204aa2cac0f9001915e63288fb082570b6c51940d98c9a02d62eb85c680fb1cc439785b50b4611ac23385d507c617c203dc0b5078e1cac2da85ab07860f041db8191025603cc06b819701b201ec07680f1033e0034395807b009201f423dc4f1026d036606c8196825716ac05a83b70786064409580d707860edc2d58191032e1ebc582807d8f5e312c5b1872b0b6216ac2628c0d096a24ec03e899a825702d42d183c3075e03ec06b81970f5e2c146068429187a150c0bc812b03550f361a582a885b71cb439588fb05b62a721c1c64d149a12c433e43118ffa1de2172cba90ba63022121cbfd1fa2315208ec64d0b8d036e398872f048502d61e385b50b5602d47d482e513c600ec08e897d0702003418880da8703072c2c9431181e603ec49c42e593fa02d216dc111172d0aee32881e5878e17642e341998ba62bba095c3c70b6a16ac0cc4129878e03dc3288f8682471d143c0411f862e1efc322411d8c9a289a05ac3c1076e08fa04ec5df0c6501ee03d888100fa224203dc07900f6244a020c7310e5616ac1e183b7016a01040c8893c808302d439587310b6a0f0c1e083bd076e0ebc020810b013a03c43d888bf120a0aec0cb8079156e050c57440d98f5e2c1204ec0d9016a16d42d5809d023a06bc396872b0e622a9c2ac8363005a047c0c38129120a1cbc55285130632048c07f89f30082042c05a88750b6a0f0c1e083b700f201f445f89a301da005c11f80111f520714006879304b207a409581e4823b1cac398802d023a3eec54742bb8b56036405a85b50871027621c809c823f1cac398802d023a2a3c2d885ab2136047a13bc60306961514373411f8eea1cf4411872b0e6204a4482872f154a144c18c811e824706bc13b411d8e561cbc3988aa50e5a) (ReplayFast.packedGroup 6 0x53639787310be504ae80081da81c7096411340479522040449f40458bc6038a021c043008a011c201807980a21cb439583c30b6216ac1de83b705ae058409284cd13ea241c5b481031521015e32b873880ab01bc396872b0b6a16ac83f843d127e01e45374047808a1cc4397804680870114396872b0e5e1cc41e185b50782010c46180ef0806011e2ec85f0808701140238403008e0044069804304220182023c04300a21cb4395872f155221dc2d885ab077a0edc02b8013008e2da42668b59152212cc3378b6100aa27d2071c6571f41011e396872b00de016c5288043008d016e395872d07860ef42d88161120e01443978aa9008200c402d8adb01562af202bc72b0e5a0f0c1de85b102c2241c02885ab076e06440718183127d015613682d0808b0154395872d0b6a0f041e1804501de230c2d583b70322015c49f40e395d22af406a8b1280ab1cb43958055127e16d41e083c3008a03bc02b88c280b7144c23e827b036600c407183fb0eb61f0c3ed40578e561cb41e183bd0b62058448380510b6a16ac20484cd14a22a4401881011579015602180510e5a1cac43b85b10b560154006808d011613340f089a480ab1cb4395805514a216d41e083c3008a03bc461804300060144396872b10ee0f0c2d885ab0b460ef40b089070f3603ec0b58031098e13f45518ad11522125454e4055808a4282023c0510e5a1cac43b83c30b6216ac1de83b702c2241c00680fb01f22d341688a91020627d2022c72d0e561cbc55480550d6a01540a681890e561cb402288c3036600b402b87fd0eb20384071812b10261f0c3cc880d101e20a43978aa90e42011c4c3805b0422241c28981250d7104ae03780410e5a1cac39085b50b56190c322812b0de6300a023c1ef0e621cbc0fb81d5213e011a02bc72b0e5a0114461805503120534016872f1552010439087971022190c308804703aa081c4c3831703ed011602a814d005a0144396872b0e5e2aa41e185b5078203b402c805700de261c48383170362144c022819d152207844d28085127e04040ca814f06b61dc44fa87fd08ea1e5c0de81f883c31cac3968a6f00a20104306866a833b01447dd40458e5a1cac3978aa90a2601bc02885b10b56022404389a5127e0d7c0228195820215541224189805a0144396872b0e5e2aa402083c30b6a16c42d583c10b32165c23e8477118629bc076805900ae0224043806f130e241c4d2893f062e0d7c1228183820201120a6c0410e5a1cac13c827b130e0164461412b8e5a1cac2da85a30c2211242368a8881570144396872b0b6216ac25d804480ab1cac39680ab120e1cbc39885f9040e01544618ffb008f16d42d183c1075e011a055c0ab02161cb4395872f15522944288802d0e621c840d88319029a1dc43fe882b0d7217e4108812580a21cb4395872f155216c42d583bd076e0b5c26680bb93ea19bc54840ab8e561cb4637890714a200b4398872f0bf20844055872d0e5601442d885ab077a0edc16b89f501762da4081804481571cac3968c6f120e168c1d783c3035625cc528802d00a21f145b880ab163502ee396872b0b460ebc1e181ab12e60ae45a48b130157065405540b998be2eb415c8b62815706b4396872b0e5e2aa4288804108f2014439085b10b56168c18c810f153a140c34386b7104a20ac41387fd0fee1dc42cd814f097201162668a9080871cb439585a3075e0f0c0558019035625cc0d6801b003a00b4020872f008a294423c87310e4216d41e0803f0bf2230c021827b120e02e43218611008f11b4135804681731cb4395872f15520c64288804108f21c842d885a3101a204440787fd10521dbc3ec86b7029a0fe434384dd033902ae396872b008a29441e185b50b62168c1e083bd075e03bc46180ab0052009c0af81ab120e25cc0188abb014e2b5c13589cc81571cac39685b507820f0c07788c3008a1cc439785a3075e17e456b846d008e078413540478e5a1cac5448041139a185c055404581720f8c85080b9024a18441f180410e561cb405d88c308fa09ec0d9872f15521c841e185b10b460ebc0168019008e01140d58987120e25cc18b85130c86203440788290ede1adc0a6868704e102e6395872d0176230c39883c1075e2a2405c812b004a02ac13585d5211502ae396872b15121cc44e6863901562cea095c72d0e562a2409580b90176230c39883c30b62168c1de83af02be06ac483897301522aec59d802f0c72261c2f59092825702e402084730e561cb405d88c304f606cc39083c30b460ebc0168019035625cc054864301c220443fe875881770f0c2da83c11f5d02e600380010e5a1cac020872f0b62168c1e083af0c22185c4e6826b10c6078c012801b0052241c519902d03110146396872b0e5e2aa402087210cc60144840890703620c6428986b9104a209c3aa880b017601bc05c803f118609ec23e864301c61844018802f14a2261c2f581251512424c09541258b6a168c1f1846c817302ec037872d0e561cbc554866300a2420448383190e42144c35c8825104e202c3aa81b10082027c06d88c3016e02e44e68a8904e611cc30b864281b709ec23e80de81771cb4395872f1552198c0289081120e0c6439085130d7220944138755036201041e185b10b560edc0c8893f00f6230c13d847d0176036c04f802301be)) (q (ReplayFast.packedGroup 6 0xb7c2b880fb189915c601d872f0e5a14b45128a230d9e1a247e8404f8b7a16ec396872b009e0d44371404f809e15c42eb86168e6b1854309826c8de71cb43958a7714f21b3453842458e5a1cac12281e1148e1b34522461781f2185a24ac49507bd1b4640c88008c2f0d2c2df85bd0c2d1666398872b18d6310c62a84430a5a166235bcc2b186a30cc61487010d6b010c30380408c2f16ec1de83af044a0aa4186801f0c2d18ee1e083bd076e0ebc5dc85d31839185e00686170c751a362dd86408cd71c0436c464584c219061a582268c770f041db823f038e00447de46178b7e00341e083bd001e004c10b8fbc8c1b023c21e45718bae15c22cccf8d13750916396872b048a290a2b8cb471686175459d8701008601043038b36809f175c02744798b9231421afcfb5078616d41e0835e86f73ed483f404f8ae21cc439685b10b460ef41d783070baa144c02784fb023e0e8c1ab84790076287c50d837b0e02184c30a826d17b90dee1d783bd060e00ec28985b10b4613ec08f8c7317b62ff462a837b0b310e8e00f83a286f700ec2dd87310e5e1cb41208615044e28ac5148331053b1b341bd411f875e0ef4183872d18da2f546358bf5189a0b7c26a803b143e1b3c3668fd0809f144c1d783bd060e16d42d885a3023e090407d804f0a060d5c23a803b08ca165c2f58701053a311a2f5c3af077a0c1c1ab803b0e5a31b45ea8bf508e6287c2ccc6cf13a9165e1d783bd060e0d5c01d872d18e631ac5ed8bfd1886110c2cb86cf1425013e2df83c30b620ef400f819f001a04d42cc804f02c11666398872f078616c41de8f9f0bf1144e1d783bd060e30ac61a8c33178e0f4c5f244958f9e0d56380816d9032200430e411f875e0ef418385bf0b7a16ec2da85b10b460f04111822701f60d54281835708ea12bc232817302da033c068807b002e08dc0448217023e12542398c2a892b16d42d1846500761cc47eb8a0f0d121252239cc6b09ba2e3a08fc03b0e621cbc3968721143e282c4d68a1d1436255c4948a0112f611cc1c38273035a0d8c304811e897311e42898c3288f312e423c45718bae15c22cbc7310b2d09d6398872b04ea26e22cbc9d5141e00ea2b8cb470baa0fe22aac24113a9154e505868b14e9153e398872f152e1a2c50d4513984a13645c044b989aa13745c444a3898a19f224ac9ab1f8a310a1abc35716ea21841708bbe88f3315426b8b9688ef1b6480d849c88eb16fc2de8543095d0d560cf801f06aa01421fcc3af077a0c1c59d8b1f16862c8c1e9c70112550e8e079819f027d0dee7ee8fe086ef03cc0cf817e86bf0124078435790c20b7c1718b7886ab16fc0068319878616c41de81350092058218bcc4318421cac2d885a304e22e1428184dd13890b6e380861c853b41e45ff827b986a16c42d18503173213741708a0a81771cbc39580ba84f31c04516427594f2185453940bb817609d43458689135909d6395872f017600ec34689c484e3007c0cf80d084db400c0ee4249979e0b7c5f6424595261b3c54a41f997a6318c16f8bf083c71cb401d89f70d9a27e20f0c6d30da2010a0cec18915021b3c53f41898e5a1cac51e8a410d9a28fa0c1c72d032e28dc3668a3482bf0b640ee414f8c32185c02041258e5e1cac0218665150d019e5318a610c16264a032c06700020192070c37300a9036e2c1871e817726bc4e589c281570ddc37d407983361dec42187510ee6037c1d1818680b7121c2af85b880ab06dc0c84051803e0322023c2b5057236ea021c3b7077a16ac2d883c30e561cb443b805100aa011c48384cd00b6010c5488191127e04144fa82d705a200443204047808e010e0218055002e0144396872b10ee060c5b4800d00220492023c0510e5a1cac1e185b10b560edc266805b008d0156028872d0e561cbc55483c30b6a16c42d583c1076e016c07888c3036601e40859097120e0c642898055104e1db40a584cd008f064402340798e561cb42da83c10786016c07888c303661cbc55487210b620ef40af89070632144c02a8827104a1db435c807914a200c456580ab029d01e62d885b50e5e1cc420485d90be61cac39685b50786016c1de85b102be241c20485d90086008c3978aa90e42144c18c8055104e209435b86870d7221dc05d8079033902ee01183c1077a0edc1d7821704b207b4184834b010f08fc110407980a21cb4395872f155207247dd80ba80ab1cac39685b507820f0c02d80f1118601040d98043013e1d5402a80da80b7078c021809f0e5a1cac43b804100b600b400b80e5001a230c0c481b304f611f4070893f0ea205a40b1816b1086292c4b98aa30ef60df42ba819a80b71cb439580510b6216ac2668a9103c6010c43b83c30b6a0ef40b0890700b624fc0c48101001a2d6455e802308122d741fb8a5080b701441de83b70e561cb42d885ab099a2a443978aa903f219bc4fa82d100f2078c021806f10ee16d407c800d00461024528873500b62694461808703c107e6395872d07860ef42d88161120e01440f1804310ee2b6c5b48143172607de00f879a83c7003c0098078833b003483f8189127d065632a86e283130144396872b10ee16c42d583bd076e13345488183020a04044fa89070c820b420c1c72d0e5601442d885ab099a2a443978aa9077a0edc5b48b590cde12cc4fa829d16c1) (q (ReplayFast.packedGroup 6 0x91241fcc35184a1cac2d585a31842152439e852d150120e612c802101a120ae1e4841d02e6034223ac04f0e5e1cac2d885a308e91a3e301868e9053180c14e48278b6a119c2d18465009e16c41de83af17aa2f6c5e58bdd0886180c14e83070aa613ec1e5868f8cb6171a2a9c68f0e5e1cac2a947938796013c3c948258e7a110c597481b8e5a1cac53b8a3b0d9e29e240cc4a50b8d204e02783bd075e200c405830890230f242d885a309f6119c2da833106be11b420e852910221c0462a8b4308923fba408c72b14f2112423b8b3286bf013c1de83af04b2008440183090f3a067c1af800c9017096413843178b6a119c2d184650de61cf40a78443165e310c12c8701062d20262d585a30d9615242d884fb0ede2f2c22186f29007096401081ec900316c42d184fb0d9616ac2a487f70972009417b80f502760d2c0be82a906f641123fbc5ab0b461b2c2a48245869609123bec03b18da1cc439785b50b4611946238a0f20f21df23fac24104e11a8609a86a1026d0656396872b032906761988fd0831306240f0819c8fdb1cb4395886710d21b34435419d8e5a1cac0ce419197ea0b7c635412f878616ac1e083bd076e0ebc1a580f9055205fc0be830d025e067c006826b0442022c0c847d9833e007c0bb813706f600323e1c0f90b560edc0bf817d018200340458054892f00648424467809e275c39587310bfe18d413085b50c66168c233849707921f6406c87c280a70f041de82170032014c3cd47d98bfe1cac02787310c6610fc31a824104c216d42d18467092e1efc1e487c781b23e3a3e2cf910f491abe027872f0e5616c42d183bd075e0c1427e86ae892f16d4395804f0e6217fc31985a30c6a098423383c913ae125c3e2804f13ae125c5e3872b0e6217fc31a82610b6a18cc2d18467079210fc3968bcf0ede0f7c3e688330f4a1f8c3e3849d093214a425887d90fb70d4437347d9977e013c397872d17ba078414b82ab0d0a19842e347c78e56013c39885ff0c6618d413089d7092e168c2da84670792171c32987c28f8b013c2e386510f872f4c2e48bd6892f16d4395804f0e6217fc31985a30c6a09842338241087e275c1de83af092e0c1c3c787bf186630d45f282df03ba1e343c387f310661fa43d287c30a86078c19889d48f870b7c01d872f0e5a30947f481e10d9e12743448a2e8f1f1cb439583510a8e1b9a24bc04f0e561cc42ff863504c216d431985a308ce0f24120843f0e5e16c414e834b01f208942f985c71ffe07bc329865f186630d46178c2509f607643c6878f0fe61ee43f4881f0f860a8416c84970b9222ca24bc72d048a1a5429484970cde199c4f647c3838a17445d247bf809e3ffa3dec7c702c11eee16c84cf04d91ebe02785c68f27197c2e3475189ba0f7a23ac6591f161aa20a6c04f02990a76396872b2019013e2ec85db053a013c04f85bf0b7616d42d185d508da1e4c2dd804f013e0ebc1e085d504d6089c11185a30b6a11b43a88475053a16fc2de83c30b6216ac2eb80fb0f020d4428987bb0f5e06ac0b984af095a04c400681c70af213323ddc5d70d1a013a3d7c04f075e1d441de85d7060e027c1e0826b08ea07bc398872f0e560f0c2da87590d1e0f7c3e987f30f1a1eec10880ef0f5d1eee1d78751077a175c183804f013e0f04135875908ea07bc398872f0e56085c3dd87af8f5e1e643458a0f03b62f523ddc475009e027c2df803f009600323d9c9570152228a3a8c5db0ea11ec65ed824718d51ebe4b480a711711e664b380a7116d1a3e397872b0d1e3eac01d468f8d121a3c5084747878616d41e080ef001e03b223ac5db009e027c1e083af0e8e11d23bec77d04d91e5e4ac80a9114911d62ec84750b760a74027809f0b7e16d42d185d508da1e042eb868d80da310a23ac5d908ea1a1c2dd829d009e027c2df85b50b460ef41d7868d060e175423687590f271cf43c0c54308391d664d5872f0e56270434589bc88eb1a1c2dd8227009e027c2da85a3077a0ebc2ea85d908da1a34183847517aa1d64541835117ba1c04020803b0c0e07e223ac687075e0ef4183872f0e6217e41f985d90baa0cc414e804f0b7641b4123851317ea0b7c23a84cf07ba1f3441987a51fd111d601d829d01f6168c2da804f013e11b439784750e7a282c3bec68914211dee401881a853b17642ed829c8ef319a425045538aa629e239fc73f18d51dc613a877118d90a762eb804f013e0ebc1e085d504d6168c2da846d0ea20ef418385b109f616ec397872d0e56089c19887790a261dcc08f876f0e8a112412380bb138226f44df8bfd053a31523bcc5bb009e027c1d783c10baa09ac3bac351044d1dce04f83af078209ac2d185b508da16c427d8513023e112413a4745986a1d14639476f8ede2f6a3accbc708922f5239ec7590e7a30aa3b8c72d0e5629e453b86cf069628ea3b7cbc709aa2f3a3b6c26b0c811d6e38086ef00851d66223844918411d5645180a712ad1d46027809f07820ebc34687478baa09aa3a2c4d518ad1d0e2d185b5013e11b46368c2b187e1cfc22286f28e7f30ac26a8c4c8e7b111461f404f8bb6013a1afc13706be032239cc081047d013e2ec804e8633067c18c80ca8c2f16ac2d180fb0a910fe61fc8b4683c7078c0f0872d0076078c3678a248ae30ebc1de830718da2f546358bf5187e) (ReplayFast.packedGroup 6 0xf2c2da85b10b4612bc3b88502825f16d423385a308ca047c1e5804f07820ebc0a6826b025e0fe439e81950322206423385b50b4611941d783bd029a04bc18383f90e7a087a0dfc06d187d06461d783bd060e06fc0c8868d0796013c3ac8701048e04945eb82438ca2171a10fc04f0aa62f6c3d88ffe832306445ea41bf8e5a00ec50986cd141906561d783bd060e1bca0a6c5b508ce168c232811f079616c41de83af025e0c1c0a686170313062428181bf187e31ac63683af077a0c1c5ea819100761c1404f87210746154c2f584730882153c13986430496201c42187a0829b0ebc1de812f060e16d423385a308ca047c1e585b1029a03ec0ca81bf875e0ef418383a30b2e0d5c2a9803b08861c04623414d875e0ef418385b508ce168c232811f079616c45ea81910ae205340cac5030313007c18c800c829b0f2c397872d095e0e8c328847318d228743328a1e825f1e4c08fc11f0c0604bc1a88194825f09e42d885a309f6047c301829d08ce16d41de83af060e04bc6158be518662f1c16f803b0f1e11942a98fd70c261a242a7412f825e047c2a386030e5a1cac3ed412f823e180c14e83af077a0c1c2d885a309f61b2c233804f0e621cbc1e0882706a2089c13585f10be60e8c1f981ef09720d5c095411f88ce1cc439685b50b460ef41db811f185630d4097847517ca05344fe8ba50486062423683c90c0a036461782cf18520ad4377804313e2184c4f34189823e090c5958c25025e11d45f28c3508ce30ac398872f0e5a16d42d585a308ca30842a4852d037e1cf441f818914f629f453f83310c2a3f744dd8c2f043e0362121c243029b047c097814d079218143e3414d825e11d4357811f186a309423385b50b56168c2328c210a9214b42338c2b186a06fc027872f0e561f1c2e086a7029a1aa20dfc7310e561fb4439861310e104be08f84670d6d047e027872f0e5616c42d1811f0b8204bc35386a909fa0536096804f0e5e1cc42f985f10b861df2097c12f023e18140df8467025e047c3028245104a16c42d184fb0b5615242da8465009e0f041d7826b04ea1dbc3a28fff0b32091c26a8b32825f16d42d1811f009e1cbc39885f30be2170c2e0872b0b6204bc35386a909fa04b43b8412f809e1cbc39885f3025e27f40a6412f8b62168c27d85ab023e18142a485b508ce11941de83af07a6168c2d5811f0c0a152423385c30b8204ba08fc11f04f327f402787310e5e05342f9424393fa013c12c802103d20536103879e823f047c23a82430792036423385b50b460f041de83af04f211b41358419083a089c111900f0a520cc40b9814d206a09ec18b8449167e172459b43178e5e0c5c5e78b1f177e2f5c4d48a831fba1e6218bc72f0f7e091c5418b3f0cca19cc4f2427b879203642338f8484f3090c1e4811f08ea1abc02783c30b620ef400f80f3033e1ebc3de86a08487119c13c824318da2f745a3882506bd090e23382790b56168c2a485b508ca047c23a86af009e1cc439785b1048620943f680f30be21dc42f94279823e11d4357801f0b6a119c2d18465009e1cc439785b1033e032c2f885f300b21022121c04f0e621cbc5ea8bf5189a30fc2968243099e12743f188330f9a3e0a121c04f0e621cbc39586a70d56193416c85f318d207bc0ed878d0f0e1fcc41987e90f4a126c33b8294823f119c2da85a3077a0ebc121846d023e1ccc0df83c9062e0c2413c8c6d17fe31cc5a3844904f50c5e02787310e5e03cc3e1427988ce27f42d185b508da3f942d884fb077a0ebc18484b91022206c2248b23168609e458b41bf837e311c0368b46837f119c12288250b56168c2a489fd0b6a11b42d884fb062e06243f684b90e7e0094079800d0e8e1cd423e8c55176e1664296821903be265c0df898288fb1cac39085b50b561c0426a84db09a6010c0208a8111722ab4295847d0b361fe4407880d2122182421a81968e6b1d1c012804f0aa607ac09d8c551686081c7da852d15be2c3406a88b48e67047c4fe85a30b6a119c121846d07860f041db83af0e660f2420c80f90696089411f8091011e05dc006802503551cce2d185b508ce11b42d884fb078616ac1d78549048a20044128c730aa60d2c07c82f7035605fa122c5ab0b4615242d884fb18d61d0c59d411f8b46119c12185b109f6091408f83f90ee611243b7835f848e1efa122c24308ce0ebc1e0876c848716c42d184fb048a0f2412180e306960d7a121c5b10b4613ec2338731077a0ebc399811f060e090c5ee8bff18e61d1416f803b0e6a286a121c3af077a1ccc18384670b62168c27d811f07460ebc1de83070b62168c27d872d06ae12e401d8a1f0e021b3c36682428e6709141e485b10b4613ec02787310e5e0ef41db83af01f20d2c3ec8225061a17cc2e382a10ca61cca3e1c14d0be21df62da85b10ee3125c204424588ce16d42d18465048a038c1a58812848b16ac2d185490b6a119c23285b109f60ef41d7824507a7047c18383d30de72f745ff8c7305be1df21e9c3af077a0c1c40486f30886310c1e98be88de716c42d184fb0de60e8c25c42458b56168c2a485b508ce11942d884fb048a1fdc3a28c4720f20d2c3b888650f8608923fbc5ab0b4615242da846708ca16c427d87f70e7e110c1a581888e7f310c26a8c38848b16ac2d185490b6213ec2338c6d0e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x19a4acc3c1077a0edc1d78959085a2be42138959981a10a4582493f860a1aa249ec2f702690536007814c927700a40f5493983260904068492b808218240214913804a07a2483c70108ed241600b87f891f7150c1e948c380520fba45fc2370026073a45cc04f078e3f4a45bc65509fd06fe2da85a3037e096423548b1802222c245acc47084e3072254c12309511a46380869091670b7c13648b183fe073a431c865182a218c60484b716b1229e2d585a3093e15223e3c1ef0f8d05a6003800300a60f1c0b444a587e212948124633809e1cc439584570c65229618481ea91230f242da83c103ee067c43a80ca910303f420d48778006072c153405980b203ba43ac04d01e121ce0bb807f019121c64fe830490d727f45da48698c9a194c4358869183121ae327864d183a1c0460c486997860ef41d7830712562f82432c86318a212d45b44863896612ec5b04861877a0edc1668592908713e4355479583fe01ee00d81e880ef01bc027899100ee22c43ca807b07de014a41fc63106bd20ce2dd83ff07de14642f8482f850611ba413c02903d9209628e851507d1206e5928b270b71206632d854501f61072409c0d101960a0407848118d661a52407c31b06112036100879f03d6074418d83930611202616c81ea900f17ec7fa48018a8a03ec3b347ff85c20a623fec43f07bd1fe61e590648fef0db413e83c48fe7177c1f647f196022bfc1e247ef85be0a523f6c5c91a1d1fa62598db48fb710b42138cf68fb314840ae47d389121f36144846e8f8f0aac0e847c38ef61e2a3e0c2c703a11e7e2ed879e8f7f04d43dec51b09f51ee682186168f6f068c18647b189b20b8c08d47af89aa0f723d6c5c91e651e8624183ec8f3f08040f44799858e0a923c9c20f0f1f0b240e8478787e6133c1f7477f81fa0aa23bec5d907d91dce007800c8ee3110c3a8476f86420c62187c0fd054d0c2e18783a906151da617182df1a691d9e32d841a8ec708140f4475f8bb61d7a3b0c5c91ced1d7e10282ed03d51d667c88f7e8eaf1224237474f890611ba3a6c5c91aa51d2e10181e88e8f05e40db818d0b711b9e2e58e748dcb1b9c2e086e48e8b008c0138d368b330b8c0ee43a58b320e923a1c5cb1a8d06be3bd81ae8df71bec1ef46f9887e1be235cc6b910391cfe2cc87b68e7b146418c4737866205da39ac5cb1c911cce0f781ea8e4f0f74392cfed09311c7e0cf80508e3b07b40f481a306930c74184433f867e0d2238dc2c903fa074238cc2950206126238bc48b01dd0d261a483c48e1f178412a870d83f607a2382c39503551bf626a84d91bed1bee21f86970df31bfc31e46f784ce07a2379c37507851bc625b82b714711a3601383c70d190d3e32e834f0d9303e415346b99fb2126235bc7c507b91abe14a8763023119ce1e386728d1b004c3cd4673804e1e6a0d7c697093a1bfc29486ea80f306bc03c422f8e4a08ba2a7c54f0081199639387568c97013c849464386462d4230bc7270d71061e0d78186830b06bc0c245eb8e461c3a0d9c7230e19037e0d980de829706c40a5459b8e4a1bc22ccc7fd0efd165e3dc87ac8ae31ee43b4455b8f721d82289c7b90e9d136e3f9876689731fcc3af44af8fe61d32256c8430fdd12ae419874a892f20bc24b44a98ffe166a253c7f90b35125e3f8855a874b1f041d2419b835a066a070c08b01c1036e39580da81571cb4055447d804e41a223ac04f13a511ce009901881e306ec07840eb837603aa077c1bb01dd03b60dd80ec88330f2420c41ab836a06aa237c7310c9511a61e584aa88cf0f2c25444418796129a1f7c3c707dd0fae1e383ea87db0f1c1f6441d879612b220dc3cb095d105e1e4841c82c306e40b0415b8372056a0aec1b902b90fe61e4841687a70f2420d43c38e5a1bf21afc72b0e3d0c6639786c8862f03dc7c4429d8e561c7213dc72b0e3509e6395871884eb1cac38b42738e5a1bea125c72d0df1091639686f6845b1cdc029421f809e08b20dfc5e113ad06560cf80ca8323177c230818980460fc20a6c0e5012d047e26a852d1fdd015e23785a108d1014e13c805700a6013c08f8fc3185217240a68c2e829f1cb46368bb118b630446348b650dde12ec15c89ea80af09e43978053009e1cac08f86570d520b6402b84cf0e623f0c2f885f307e607bc0958bd30b922f5c0a6cfa91f29014e08f83cb009e1a3c13c811f0796119c027872b0b6a168c1e083af00a630ac61a8c33178e144c380865f0b8e18140c88465165609ac39e82471381014e08f83cb08ce16d42d180530c0a05342368780829b014c08f854300a6047c1e586050836013c398872f0b6203ec2f885f320be005c842412f8482089a092c553029e02ea029c11f08ce013c398872f0e5a16d42d183c1077a0ebc232812f0b8217c42f983f303de014c1838195029a062413583f90e7a06fc1ed87d30fe61e3410f85530eb21c0424f8247024a19f45eb421f97b61ec40ec41898b46053430b83af077a014c18385b508ce119408f83cb0b6206220a6c12f023e03ec0a64053809e1cbc398812f0be617c42e0811f0796119c1e083bd075e03f40c8826b06960a9c1548221061a07140294191823e03f4027872f0e6217cc2f885c107960f041de83af06960a9c154830d003e125c00681c9042d0536027872f0e6217cc2f885c1023e) (ReplayFast.packedGroup 6 0x244448e81cb0696218213bc72f0e5a16c42d583bd076e193c33f867d098a025c166801307022564488403f82160ebc0cb804100a600ec4c2804f0e5e1cb42d885ab077a0edc01f8077045e078c0fc821d04ee193c33f867d098a011404b8309059a004c0e4895903d60d5c49342778cc6092402085b10b56259c60e89350ae615442cd8837095a14bc2498b6d098a12d449842498082014c397872d0b56168c2a480450ca231cc4b3867d0d12229c499421d845e078c03380410e621cb439585ab076e0dec0b2816700aa1b94007808b16da259c571814311ee182c46c41f98e5a1cac0fc821d02ca059c372421d83f2010403b822f03c6087425886671032219460a421d930a08741de83b704920b5c334834f0941092603389850e620ef41db821d05ae2484304891c843b004c7dd8959126107e60208067030f17246384077877a0edc07c816301f605c462b8bff030e02ec1688076830f2ffc62b810b0b62168c1de83af061213fc63982e109b224a203bc5b10b56131c63886670cd2247a01fc10b0b620ef40ae855900ce01044c2804f0e621cbc2da85ab07820edc0fc8439007e199c2cd8841062206140c38101020a10b447b88e10c16426446c403f83f216d42d58439130a16c401f859312b213344ee821d11e900fe01f81f90b6a16ac21c804f0e621cbc124901f00ed09260208053078e00ec02787310e5e2c3c0b8822b001901de02787310e5e08ac4c28067085a042c2d1804100a60f1c01d85b1077a0edc00687f9039e03e40b88c5705a22ffc05d84ff18e6136403b422b839217ca0b8c72d0e5605c40b786e4807f07e42da85ab08721564033804107820ef41db823f0492166c4208311030e08ac166882900ce010401f422b80ce0104397872d045619fc327803e84572614033842d008231c45da834f045612844c442498e620ef41db86630cd20b5c124898b0c1e277a124c6090c1626220fcc559030201040378187062221042cd86630cce19a403380410e6216c42d583bd076e078c0fc822f0026133416b89dd0c1227a2117c053078e00ec00641f98216168c1d781ab0e5a1cac2d885ab077a0edc001817102de03e407d80950dca0b4426380e516da238c0a18ae283c716d42d58434832f1ad4033c04118ce014c1e3804f00ce1a3c62541258f2227f45d640978e5a1cac13b40678eee010463388290082319c02983c7009e019c81b8c5e80cf019c631809709b22e344fe805300ce318c4c2872f0b6a16ac1de83af060e07e44be86890d1a10e44ac8a04812f2fc403389fd03f21bc45b140678082319c029804f0e5e1cac1de83af0caa11d4354877710e21ddc7d4804398be173c60640418b6a16ac21a809700ce303402081970e02318c09289808083019c60689850d9600ec2d585a312b201042a480430ff101064c2895900ce303401d80410a5a25a4021c013130101060338c0d008227f44c04041930a014c4ac8067181a108421480970e62013c39785f1080617cc39583c1077a085c0de812518c61c040208043045e08dc4d0412580ce014c0228c4b07063ea405d8bf080cf025c2da85ab00a610d4398804f0e5e17c420183c1077a17cc36589850b46060c38081e3042e019c4b18959008a152403e852d046e0492033c0970b6a16ac029843503061c0436585a30492019c2a480450b963062124c1e3012e16d42d58053086a060c38487070c221cc4027872f0be22614396872107820ebc29586cd14ce29ac30a863f0c2626d4529826b018e0f8404f896114be06b40cd85090951078e4fe8f94830724ac0cb41258e621cb40928993133e18244ce40678e62065c033818314c2086430a89b2824b08a4398872d153e019a04bc097024a078c7c94097824a025c116c5cb043f172460a41e38b96049204bc1251f46014c02783c7012e1944813419d92b2280c503860b1319025e02989fd1f52278c10f85b50b5610d436589850e5a168c2a480970a5a01f462a819704921b34503409780a627f47d489e3043e16d42d58435130a025c0c181e3084e258c5e182df17c1025e2da85ab00a610d4398804f0e5e17c420185f3130a0f041168261043203bc033859312b2072404b41258d96014c4c2872f0b56168c0928549189614b43bb89fd07063ea45f889e30176318c0fc897d1446078c344819c870706f44c28c4b0a5a16ac36585a30a9230342da84350e621cb42d88c5f098612cc52b8a8d151610a42108959045e08dc4cc412598b6014c606804f078e17fc2e386510b9e317a05dc04f0e5e1cb41c1407d9896109c604403f8b9a2eea01dc053009e1cc43978029004e00ec84389868077013c398872f210e013c398872f0be600ec0148bdb077a0ebc013830d00462c7c4c287310e5601f42a9864b088e18e45ea403b930a013c398872f0e5616d42d581d50be617c4029802700460f8c1f2803f0c9610d44c3863900762d0c6318c6b12c6091c22389b080770ef41d781d5130e0c34398872b0c72168c0d58553017604945c78b3b05c61d5401d872f088e1e5c3448c6b0bfe3fca1eccf9107b126463018774930f013c397872b077a0ebc355905d0d4d26166038c3c930713e418348438e5e1cac421497b8b6a16ac046843892e703e40bf497189e2106a4b4c7f91895259e45a8c6683071cb40cb8a630d9e060a033c7310e5a)) (q (ReplayFast.packedGroup 6 0xfc0298067007601f42e083c9009e1cc439783c1075e09ac1118227066201dc04f878111f6025c82585f0813f01f42e083c1075e00fc029806704d6089c1988bcf189a2ccc12389d505b20b7c16e8c5510862e2203bc0f301f62f3c6268b3317120b7412389d4807f014c014804f007e07b403e803b0b82089c14f83c900ee00343ce864d045a010a03bc03b00fa170401f8227076e014c014804f03da0a7c198822303d20f0404b81c707a623ec11f8529017a218c1168bf101723f6c625403f80fa049401f8653045900fe01f812500b301f4326822c807f014c014803f024a0164029803b00fa0f240068067008a013c398872f0b6216ac1de83b70cc2129416884cd00ee004c0a785f107c2119c20881830e023e7203bc07d0b8200ec2da85ab087a23ea02cc9fd10c100fe07c80770176124c001825900a600a403e85c10076013c2d885a3077a0ebc01f817501e605ac11284ff06120fc41f781eb082201644fe898e80b316d41e08058807f01dc05d8493000609640298029007601f42e0804f0b6a16c42d183c1077a0ebc1e9809f043205a407984ff06120fbc0f5803f01ad027e03e85c1017601dc249866107820edc112809f017b08dc4304077824a01f432680bd008a1bbc03b40bd80fa19341ac80bb09261cb42d885ab077a0edc05e80f302ba2da416884c7017e05ac06f89fd0941037e4f588e70202248a05fc3bd00fa19341db835905a22da4022872d017e07844fe84a113d6239c4ec810102d2248a05fca8d13de040c48140bd8b92049205dc0fb13fa0b9204fc9fd047d025e2da85ab0c1901f601d83c9009e40a203bc5cd10d5019e01d85fd0c6501161158c66807701dc02983c703c602ec01d80450b6216ac262801300ce2614398872d012e0d3c2c9886300fa109c5ac8c1517c20adc4f4860913d501f6397872d14b629643bc89dc808b00ec02787310e5e0f041db821d047e01060e385f2807700ec117403f80b2024a01dc03b00ce014c1e3804f1fa6193c0798fbe8077014c1e3872f0e5a042c01f803b008201140cb8a9a808b010401d8067030e00fc0858053078e1cc43978609032e2a5a020c18700ce010445a403b830e019c02088b5030e00ec26c898500fa014c1e380ba8077133c0c380670082014c01d84d1013e01144b1409f98ae067462a403b8082133c0fc80530076013c1f88067030e24ac2bb8985085610b4211803f0e5e1cb439085b50b461fec25388450e8206cc2f5861107420e241c3846b013e037c05e8609139202fc46040bd8e621cbc4b780bd117907e6559819d1561061e2da85ab086a061a0cec04f0e5e1cac7e34197809e16c42d180bb116e3f4a0c3c03f0e621cbc53280670e5a181c535403f807e20a403bc067008208aa01fc197021601042da85b10b56168c1de83af00ee00fc21a819d0c9a193c27f830918e6259c0c3419d8e5e1cb42d885ab094500fe01f8077033a014c1e3804f02c90676020872d0b6a16c42d583bd076e31c462b8435098630744b384b314b619a416889dc807f0ebc1de810b061201dc01f8197130a019c2da85ab086a0674213821e833b16ac2d884c30216168c27f818718aa3f2c4af8a55022627fa0c3c6890d16280203bc067008201dc32d8651030d01de1d783bd0216014c022830900ee019c4c287310e5a16d42d581f906ae09242bc843500260e040ce42498216014c02281f906ae0ebc1de830900ee019c4c285b50b560edc168824900263eec21c805512b227fc4e789270cde04145b442499f2a019a0fcc04113fa18ec45c8052837f243408688c882cf242408788c480ef00ec3fc80768177013c347407780a60f1c02780770176059632a8fd2817701dc01d8053078e0034033804118ae03e45ff80bb030d01de01d8053078e003408583bd075e01dc07c830880ef042c2d185b109fe065c03380410e5a01dc62b8c7309b21a2c50f86070a9d01de029803b009e042c2d185b109fe0fc40b283c700ee065c033872d077a0edc4148fd30c060d5c327835105a2089411b8f9d0d12287c3bc89d080ef00fc0858053078e00ec4c2804f0b6a16c42d585a3077a0ebc21c807710523f4c32d865509fe0c241f8816506ae05744ac88eb12a6043c50041658076013c0df81ec80ef01044c2806b161d00fe02983c700761cb4395803f00ee058c0b281670dca0034020872d0b560edc4bd837b12ce23e402a8b6d0286003c571417181ca017a03bc077007e042c020872d0b6a16c42d583bd086a07e411780fb02e205745b684c512ce23e40808a5a83f3019c02081f90457172c60e421d8c060d4411241f98b620ef4085815d0b6a16ac21a803f009e1cc4397872d03f223e410e824904562782124c72d0b6216ac15580ff0b262da4266866f14b5087639683c1077a0edc1d7821d1696025c1a7859313c22d4c15a8b68812f1cbc39685b10b560ef41db82d7059a193c04b84a2843b1cb42d885ab077a0edc07f810113c2296c1668097098907e62d883bd0216057403389850e5a0edc213895916b2004c0078ba11596050c414886117c20b4415988e680ef00fc08580670082014c1e3803b130a1cb42da85b10b560ef421a893712ce109c4ac8171001a05745ac800f1196050c565403f832e010401f835d06c20d8c03b81f9045e08740f18041130a09dc124896702fa) (ReplayFast.packedGroup 6 0x1de62d983bb037616b41d688ad1132131426684f30eef0b1c183476d837606e44bc88e9005e226a3aacaf7000600042d981b50b5a06e416c813515d60b74171814315ea2c2c32c82a5058e1b762668b09097623c20ebcaf3000a000c00085a5077606d41da83ad03722b9c0eb82d9026a2bac16e82e315ea2c2c32c82a50552072416b85d701b21aec35485f10c3e1b7414e41d783de00040dd81b503721d5443d88cf03ae090405380c915c9075e57b83bb076a0efc1d681d70eb72ad4008819883af00f483781d68eab07bc57b8003000216cc1dd81b5076a16b41df83ad0372040407f85d315de00440e48ab513b6050c2628aeb026e133c278812b15f5040e0168003000216cc1dd81bb036a06dc2d683bf037221fc463802f121e1d54120875b05b2077c10b8af30392075c573891b0f1a050c081900b15d624bc09b84c5099e13c41ee8afa8eb706e40db88c7036a242c0018001026a24940868aea8eab06dc0da890b037621fc00080c9122a029c572474785360b323a0c003000216cc1dd81b5036e0ed42d683bf075a06e457c8bc11592004c5cf821716aa07c448788d5028604045bd897f02f2037409b4073837606dc039807510fd1ce6191831b03d51cc6021833906111cbe0cf837701e61cb60bb872b8ac60152390c403003a0fb2384c88b021a21f2247c06300ba145c247804e8e0f0024145827f019914162e2867d0d020dc419180428a0314142cf85008def0f2c1e3851709f51b7e2e28005059619fc1ba81d28d6b16440d5468d803204fa11ec51d0a2a0fba11dc23b047a010a345c5e70052098c0648395104d1a2622c84188c730fc431b86390bf6053a337c0210bc21bda325c5db0be9190e2f290388c7f17f422e84188c77009417e81ec8c67135c24c461583d60e4c18d803a8c1f08dc112460d848a0f0c2ce856106be1baa305c56104e5182624280f08c0f00040e481e88b7308c42dc45eb844a089c11a823104ae010a252c5db04020c9c19084a503a116e611a85db040208643cf81e700020e2c0e8831b0085154611b85508b6b175c0b245518446089404b85508af315ac2bc45b18b3a10f22d5c5830dbe09ea2d1c60507360e44113435d8c0a0e4c1ae459b873611d22c9c6e50dd6193c1e14579827a09cc1b582248aef181420c902507da0fc41f2c57f07c915460098237117e14242a881d28aa700041128223039e074c29583650aa515461b285508ae717fc111455b86a205f22a9c38d0aa309fc021454f8ada0152297c56900a914ae0e98323039d149e008820d039d142e008820d03a1142611b8013117e0c8c0e9422f805208ba268c01103fe12b2263c0210bc2099c0f644ad839e0db40e844a78402176c0e784a5800207aa251c02907e110ee296849c886f10ec2d48436894308d4239801306de074a23cc58d053911d62c6883e8873179c413442d828600f21dbc259004217fc2f083b701c510ae11383670445108e1268289044501ee103807a88431244147846e87cb145c02d43e38c06096c3ba433d867a08921e2c4b51b350f0630283bd8bce00a411383b783d2088c1c583af863a0e021d0c2270702088a099c39502660e1e2c581aa80af015c01483950b1e015c23581ab0bce120409983ee845b17fc12d85e1070e08b41c781ab044600940f681e905da0e02116c5ff04590e1e2c785910c790e0e302822487030a141b3804286f70f8435343638402176c2fb43618ab61faa1aec38b044d0d6601082e4867f06ec0dc801b00220cfa1abc1b5037224f21a7c1b5036e0d2c0bb433f83fe0172188c1bb036a0b9612c80c8817b178c05e42d397be172c5f7427784ee2c8403482d315e909de0dd81b5036e0b9406480cf00a209dc0038023087e2ddc2398be315ea01ac5f381790a52150c16a8bea85cb06ec0da81b704320b94065800702ed0b9610c81bb036a06dc21f827708e62bd40358be702ee05ec2a1845901e614a45f58be316ee0b5626b8fee85a708dc13bcb9d0b9a2fba054c1bb036a06e447e887d0152234a124c65f08d108be2f383ec845b096c113422b82360f7c10fc5710fa907e600c879a83c714540f0c587009d06ce1438738833b0b1c151419781e20a0411141878a2a127c27f41838bf61754829416b81ee13cc32b846882d303fc285814a829f16241cb86a504f504f61ba82728273149c1968160824b0a3c07840d78a4e057205fc62308dd02f601384f907e102ee09c8007027902e62df85f2813f15041e9409784460e3411240838abe159420e403b80761fda03ec03b0e8d01de01d833e80b700ec02d40678076190a02cc03b20a9013e01d85b8808700ec1e2403f85aa0ec4169403b808600fc027803b07923f4c327822d18bd010e01f804f00760f247e9864f0b92010a029c529087e105a022cfd9093500fe03e85c107820ebc0298067007e01143b6807d008a00ec02985c107921164011841901f200341a580970449011601f804500a6019c03e805918b601dc326804280ef318c380897c80b300fc03b849300fa016433080830b9621a2041c05300ce3e8a03bc05300ce01f4022807717ea2fb4328865717f21d6c5fe40778076014c03e85c10792013c03b8459004610641f6809f03ee067c44880830195027e029804f007601dc22c807d004612941f885b10b4613fc326847880ef))) (q (q (ReplayFast.packedGroup 6 0x2baa420c1b5037200940798303026902a603484930b6616940dd81b50372042c26b84fd01522104384810d014a2592420c6f115cd19c657d806916510b9632c81bb036a06dc1728afb178a2f8c0348b29019e032c1208007003e05dc5bf833120d50b9632c84930b6616940dd81b5036e06e41728af3177a01a458e80cb000e007c0bb84fd16e60cc426b81bf1fa10b9632c81b5036e0b943fd8671066205dc079883f00d22c24575882715cd20fe59e8b151622209e26b869985ba1bc2338c6590ff619542eb869910522cf45a28837104e0b6414c87ab0f4e3f6441a849b0ce21b5a41bc4d705ba3f42414c1bb036a02b405880a31111209e1208655036a06e45a28b150176133c34f8fef0c7a2ce430c84768d3319643fd81b503721a644ea82d905ba02ec575806916291fee57a806916411a662eb84cf0d3212743f18f911f020f740ec87f787e615f60f785f685cb124c2d985a5037606d40db81b9019e032c1208001000e007c0bb84fd05ca15f426b849d0fc63e040ee81bf837e01c4384457d972217245c5412b8afa04ac62785c9189104ae2a1812a8f3b06ec0da90088f2f173c57b457d8afa04ac3adc60507920362039c1bb036e01cc4558071125915f63ad812b037606d42be80690f2e1ecc1ac854318461db45f58c5307760eb45e6830705be1e723d9c1bb036a008c22c80ca8f3b314c2d985a5037606d40db81b907ae13ec05d8b8709ba1e6e451807112511e5e2a18b308ef31ecc505476d81f20d3a3adc1bb036e11cc33d8755973e173460547418ba62e8a2bec3bb076a0efc1d685430fe104ae09581bb036e15f459680690ea915f6095806b00da2b9423dc1bb036e11cc58c85cd166904ae1dd81bb036a06dc1da83bf075a14a43bc812b0bfe098411380c9019e014411183310002001c0108023087e025423d806b15f62bac57987f1069e09dc16e82990f4a1d047c88751161511ee0dd81b50192001c1138331186e1dd41a7857c825716940dd81b5036e16dc0958465019e032c41c82410002001c00f847b17921d6c5c1447b836a06dc0358177069e0b92095c779077606ec0da81b7076a0efc1d6802301920c44120876d00d61e4457987f108f603ec5758177069e0cc40954791837606d40db8099012a086400181768ef316dc2d684348eef0b740ee476d848206d40db8c37179211ec5c180fb0eb705dc1a7833120d62f9a23dc1b5037203dc23d475595fa11cc3a3cba70b9a30ea172c331037606dc120821901260b923a0c0090e6f177436ec6570b8d15f61d683bb0042007c18280230b4a06ec0da85b71792307c5c18c4517ce0b744ea829904821e943d380cf1f2220d421f846507be1d4436c84cf18821bfc2ee86570d610b965758af3025741ac57a41038b6616942db85ad103612d4598410187760ed41df83ad0fe212d457b40dd837606d40db81b90002000c0818013025621fc43d82e5020222b42be80dd02f115f60dd81b5110a06e443d8137115e043c5b785d316f50e262be838903350b96081801303bf2d541da83bb077e0eb40ef412b8206004c1dd83b5077e0eb40958b5503bf174c5a5412b8206003c00085b30b4a06ec0da85b70b5a06e409588cf0142077c3a082e51035077e0dc81b50256233c0db88c702060284009800300020eec1da85d3163205e40bb81df0dba23c408288df06960b3236ecb6f036a06dc0bc81b9119e0eec1d680dd11e6044c4748311069e0c1233dc5d30b962eaa281c5d316dd0d5e2e98ac283bf06e40db88c7077606d41da8137026a037447881050e8e237a053c5b30b4a06ec0da85b70b5a0904053867a8257000400181b9036a140c081800f1592050c5bd8135005e004c09585b30b4a0eec0dd83b50b6e16b43a0835717be0b34159894f12ee02840ef867b8192206a281c0010006040c009800f0ba604aa0ebc1bb036a090405180c91571066635d85f682570eec0dd81b5036e0efc0dc8ac3028600bc5b781350256242c487821703be03240cc8914825706e40da8ac302862dbc09a802f077606ec1df80ff025625dc4a7821703be03244d38199814e2c62095c1b9036a04d41dd81b7076a0b3414d817682070eec0dd81b5036e0ed41df83ad15ee140c081888512161cdc4a28ae701fe174c4a781c915dd040e0eb8ae70a0616cc1dd81bb036e0ed42d6810310fe22a40958199020203fc44d88ad1132133433d829b06c60b32081caf707760ed41df83ad0dba04ac081875a8e6f06ec0dc81ef005e019455a4503837606d40db81b910f6231c46786dd0255075e00181b5036e1cda0ccc12b000600042d985a5037606d40dc82d9026a2bac0cc81ef00ca07ac55a85e50bce2c2c2818afb09ba1c2401788f28333000400181b9036a0b6409a8aeb03ae04ac1008af707760ed41df83ad03311b760508ae500020c420ebc1b50372251408688d482572b9c0dd81b903ae019455a8af315ee16cc1dd85ad075a00543aa876d02561ddc18685d70bee1aec36e477782561de40eb81bb0372019455a8af3002a1d543b68af7000600041dd81b5075a04dc06e88f1097612d40828b0915fe237c0b5877681bb16cc2d680dc8ef306d400181b702f104ae0eb81bb0372019455a8af3002a1d543b68003000216cc0da85ad020203fc0a18aeb026e133c3bc802f12fe04ac26284f115f5) (ReplayFast.packedGroup 6 0x115c135812b077606ec0da81b7037214a4017876d044e1fec1988175069e0c140538ae5162a0b747e880c502ce043c03a8071110d03160db81b911d601d446240a780d20b4c583404595ce01a4588402f877e0eb413584930b660eec0dd81b70b5a02540008013001e085c262804503be06ec0dc80a716322e7c5618247096a25d446d802f1125029e0dd80a7018a223c44981f1048e2ae2062c4930376040c25a8247159207c444640a7892606d40538103096a091c0508ac903e22502053c1b5018a07c44a389750ba6029a062c1b51572075c0508948808b303c2e98bae806300cc208812b008a2f1424985b3077606ec0db85b70b5a0efc0dc806f012a3004009800f042e2e8c5ad84c5159a10240f884b501ba223c01888d6808b2f140198411082a0f2409583bb037606d40db83ad037214a43388afb0eda2f8c022817706620314028830509862dfa022c76d17c619c45e281bb036a001c07980c916fe1cec5ad824105ba03640ee8c2d0f1a12dc022455985ba07743c6878b1fb21ea424e849b052a04140b340c5836a06e412080c513aa0b6416e813516fd130e16e8fd102ce01d4038889c869f0eec0da83ad0372009c09a8983026d0b4e0da81b900d2091c4ea8fb905b20b745858aeb09f202ea06fc741180100ce30280328153178412d8636814b01a43cd407980e60372019c3c90256124c2d985a5075a14a40548033014a0d3c27f84c300f2176c2ec85d506be210c26c849d0fc63e4406f82d30ea2282c1718bc485a716dc1df846f09b20b4c3098c0f0b963162169c1b50372286c4b5810d11fd037e0da81b9144225b4086890080f30f240548033069e130c2d985a50256124c27f852901be02941d690530b8e09ec329884300de06ec0da81b709b212743f5859700f20b4c1f88001000e024c0bb83310ffe09da169cc010b96309a03cc4d9093a1fac2cb87e31f220ed42d68273037606d40db8fef07ba11c416982e10ffe1de445189571252288450f837f0af6156403c484396f6172c5c5484189b23f42261c3bb075a0c24186865320610d3e054812b092616cc2d281b50372130c16c834e898703cc3ce434f815204ac07981b5036e06e4294834f004a0bdc09b84cf02ee0cc47e882d2869f0eec1d6834f060d029624985b30b4a0eec0da81b7075a06e42618b410eda2fec05280f302ee0cc43ce82d9060e3f4401284cf026d1e7609a80bb004e13ea052c76d0b6616941dd81bb036a0eb40dc84ff06122e543bc88290f3a0294384811110f120a60dd81b50372028408987088f3b06d40dc88d1022225923bcc1bb036a1de444f80a112a91de60dd81b5014a02bc44144c3982e124c2d985a5077606ec0da85b7075a06e43d9879d019613ec2048c3115ba008400f82cf07ee0c345ca89fb12ba043447940df825606ec0da8529098604ac24985b30b4a0eec0dd81b5075a14a441480df00d22c2c3b68af5108213fc1848aeb09b20b843bc4841836a06dc0dc80f302ee0cc47dc8af3004a04d409b82d9099e3f4206fc829025616940da81b7075a14a45728b410a8e1db413d8b4516421e6c07981770662037c42188408f371db45908b41092616cc2d283bb037606dc1d684ff162a0c2426c82e10f35210e421825b1f722c72421c3bf075a09ac59c870108ee133c26a84a3165121060dd81b70c7a2ce4380891900e2225a414c12b0b4a0eb4294824110522d042a3822704461db413d8b45066209dc06f863d16721c0423b84cf09aa136459490671629037e2ed85d9163a3f7c3384033837606d401982411052033c59e85c9166900ce294812b0152037c42081bb036a00cc421801f0195210e09583c9092616cc2d281bb036e0efc1d685291086171c2ed85d90baa13ec338826b09aa3fbc44a8917014a01c4572403381520f2401985d9108900ce294812b0152037c1e480330bb621162e388438256124c2a3876d0cc100ce0dd81b900661cec3ce82cf093a1f8c7c88f8107ba0fcc03281ef03b22bcc0348b1c908306ec0da8b0b00d22d04261c3590f661e7406780cb0482007c019c73b059e0eb41dd830d092616cc2d284fb098612743f18f911f0200cc5ec8b0b172a06fc0ee4033837606e41ee8841157e00cc01a887c908306ec2cc8af3158a06fc01988a28e770eb41dd830d092616cc2d284fb037606dc57d8c3116fe2f1426c82e30f35130e24985b30b4a13ec2618c3116fe2f1426c873a89870eb41dd830d03760b3c24e87e31f2240f47c081d915e62dcc56281bf07ba228c0188118859f135426b8b9481bf06ec0db847301be210c60940a9879203642eb80a90b8d037e2d683b5078604ac24985b309860eec0db81b90b9e302c5cf85470eda306c42282cf0dde0ad406f8b54815304ac29480a9037606dc2398840908b2fdc2e78bde9087174c5d948418cf620fe60985d1173d1e5e2598b6685cb2ca441f8b1c8153196405485d70f6602f43fd82e50f2e2c22172c5b30b4a16dc2d68069162a0b9416c82dd163a00a40f5881b0402174c58c42e580d22c5459e84930b6616941dd81bb036a06dc2db85ad075a06e442184cf07e200a4182881b0986059c2598071114102a632c84930b6616940da82e510721fec338884109fa02a40348b3d162a135c0df88438de22c420dfc1bb036a06dc0dc81be815319c45728b090152)) (q (ReplayFast.packedGroup 6 0x1d9e2eb87668e8f175c3a343af80420eba43ec65f110102a62ff80a890f703dc4b843b7876e131a0c3c57f030d02fe13e80be845b06d4116409f8c02027a0cec653033921e61a589728f030f2c3c048718c0a0f4a3cdc0250f351e5e07a879685cb0dcc17244a38bce128a390c5d90e41059e1ce81668d6b0e7435a486b8bce230a092c4910249092607e824881af0cb406b45ab872216aa09ec56b02791dfe30282268ebf197c3bf456f804a1d7a187c65f061d03862b480e0815715bc0554869879240a2432c00d00be03cc194c32902b9218e2d7843c90c30dd4422c56704e5210e1e39032907f0b2c0e6433d8c060cf2414c36505ad206e26e83dc8c3b091c7e6861d0ff71b443c4479b8bca0c0c0f647978cb20bec15247918ca61a023b5c583053912f625e903f0ed51e0e2f285c688eb1ba4372865508e91de62ee811c8eef195c277841a8eeb117403a476d8e021a5a3b3c6bb0be11d1e35d85f28e4b1c941ef474189aa22ca34fc69f0b8d1cfe139818307851cee30186ea8e67180c37447098bfe0362338c31b061918be10385db0c2707ac03185f7063e035a2d2c23d009d15ee13e823e8ab315646d484b51ced156625984b71b39140e07c8339054d130e19b822488ff15fc27e447b836206b426b8116882b0c942908160875f09640f443578bfe18da1a7c60508310b96048854e85a70a1c07842cf8bfe0984113429f8fd6127213bd07307ca1fca0f1c303098d077e1f7848107e1075e1b682cc837f0f4c23f84168373000c838417586960e0a0b3c59104f504ae0088f968207170420d410184ba093c02140df8cfa0c9c34140a781f20a9c18d82a8814b0e2c0e983af03a1028e23f865b0106196c3b381e3083901e625a849a80eb17f420b4073801e3e5a022c605074e0d1c2d1859280630df419a873f033500be29481b9075a16b40db81b503760eec2d2812b092600bc2a4803100e601141ac8603043a0d4413b877502ee0904079830500ea01ac5c18bc90ab22d7a03ac1b5036e06e45738aeb0ab22bca039c0f920e901162d685b7036e06d40dd835102ee10d4019c003012900c60178031037606dc239874700da11ea018c03100d201b457e4031965a01ac572402f805e00cc208812b0a520114018807500e600c4294812b00661044017804500ea01e421f8003000206d40dc8fef099e135c09b850280f300bc019843f025606d40dc852900e600040018fef099e135c0514031808a00bc1eb8033082216cc0dd81b70b6e00c404a800f081201e43aa83f706ad01d621f83bb037606dc1da83bf075a3fbc26784d700ea025457785d315ed01d61eb85b3036a16dc0dc8001000604dc5758b7b001e102455f83f700f101160178033082210fc1e4812b0a520114018807500e63fbc26b81f715d501ce1e480a503ee00bc019845d082210fc09585a5075a14a42a3829d1fde16cc24983d70b4a13f41dd81bb036a0eb40dc84d7059e0d643b683050d5601cc00b805f0bde0172039c3d70b6616dc2048abf07ee01ca052c033005e10fc1e4812b0a5207dc16a8b7a80eb0f5c2d981bb036a06dc2db81b90002000c008840900f201d41ac876d02ee2f045ef83311fde20dc26780a3826e2dea03ac1bb036a06dc0dc83f70eda05dc1ac8ac706622b147f78837099e04dc55f4045837606dc0098094806316dc2d28033005e0f5c2368415087e04ac24985b307760eb4294876d0ff600c40ba80f3044e13f402282410c6218bc12d80a7060a126c3f18f8100ea01a405282e50c9a1ac203acaeb0eee2bca018c76d0ff60f5c24985b30b4a06ec0da81b7037205dc198803115ca2bdc03a84fd15d6135c41b8fd10e122bcc41480a304b6252a03ac1b5037201d2018c1b7036a05dc198876d0ff616cc2d285b70b5a06e4034881b006201d603a82d9017603162678fee80eb06dc0da817706621db43fd82990f563f6424d84b5008900c603483d7092616cc2d284fd162a135c0df8fd0805f04ac24981b5036e14a4017803100e219c401485e70eda1fec03a8045014e126c3f58597018a05dc198829905b2037610081ea818b04ac017803100e2124c03a80450066104406280a7067e16cc2d285b70b5a06e407980dd00d2206c55c8b15166a050c21788f481bb2bdc2e58b02818b04ac24985b30b5a131204cc24105b501d6017803100e20114018802f00e201d4095876d0ff619c42f38029092614a41598099014f040c03481008133126c7ed87e10fd60cc43c1859707060a5411482d90e66070a03ac3bb076a0efc1d68aef00d22c62038c1bb036a0d62018c033082206ec0db8095002600c43d980de806300cc20881b7037602540098003005e04ac0da85290062115c6008ba316b612d40bb876d06622f8c1598fda806300cc20881b7037602540018099082a0f242d281b50b6e11b42f3803100e210e40bb8277053e171a038c03308221e42018c5b70b4a00cc2368411036e06ec04a80130006000404c8415025606d42948031043205da018c3c9087200c4198822680630b6414883bb036a0eb40dc8fd10532133c3d581371fb20c2424d80d9107e12d43cb402f8066104420a812b077606ec0db83b5077e0eb429480310d12115c135802f163a01a4579876d08e6089c5e08bbd17360cc45a782b3096a3f6a017c0330822105434483bf075a) (q (ReplayFast.packedGroup 6 0x172c4b38ea293b73a8c62e85511a41270e6328ea70aa234924d0c5e3001626842e3864d1383172c4e149a18ba6178c2e589c113423692208c5e3082126864dc85c10bc6172c4ec8db310d20b7436585e30b96002c0038ddd0a5a17fc2e78deb13420fc4267849d0fc601ac7c08cd503b607bc45f49d99372042c2f189d78522001c00184d0938337bc2e089c093a7172c6f749d18b9636524e7c5cb11c926e62e989b8939b03cc70649cb8b8e19344e4c5cf1edd271e2e78d86938b173c7b549b981e626e24e1c5cf1bd527060058fd29373172c71c85e3001626e42e3864d137f172c2e78e40937b172c6fe89bd1c6126e64ae89b90b82178c2e58dfd1c8a23944de88691c6126f625a85cb171614b424d87e31f0201ac0368cdd1a7a22fc11b850903de082c4ba81d9048225c24aec00b12b926e607989b91377172c70649b981e6172c2f189b5800e000c6fe8b8b0c2926ce2e580f3000e000c6fe84d11c1926c60798e3e935f002c4d08720935b162414e49ab8b3202b43d844c58d761ecc33f8567098926864d080d8935303cc70749a781f6378a4d2c0fb1bcd25b600383bd12da23324d1c43f01311a261f6868907e126862e085bb133e1aec1f08927924e1a9a4cfc6bb0ece17dc146874e933b2fcc2a88d008f8f1f8c3f58f810b2e076c3e387ee93373f64480499981e6380a4cbc77b0ed925de1058976867f136445787fe83ff0cfc0ff49939cae193472a498f81f2391a1dec25b0bfe0ef24c6c64d0f65220630090388f671aec34046898f661164440868893170a64120898986621dfa4c3c00b02c926160a182ab020d18860ed87c705290dee00580d90c4218ac32687670d760dea4c1c23703a5260635d86a692ff180c11349678422100c06b88c2825b04b40f544d192ce13424bec6bb03a6218634088610cfd1bd6340867f0dea13124bdc3fd08dd25e610581d312ef0b2c4bac043020225ce1a2822092e30cec11c822092df002c81b4865800e222c2018864916318047f347958cba3f4a309c2070c25035e06b85f689a3080430a81eb03a2073c25683ad0b6e0eec16887cd0e8e0c220ffc4d10f2a07fc45881eb03a209f41c98739008525b61d683bb0611259e10089668c2b1e7c10081d10c2a073a4b5c2e303b525a639c803a88231ab4353841107e1259e12d81e892cb17fc2a848c187220d7a31cc56b0879131e2a882371181099e23082670c72131a4b1c25907792196432817084ef17f413b496190221a02431c86309fd257e07d8e9c92bb178c0b2495981e603ec7164957856e3a124aac0f91c35254e1cd863108f125460798e00929f0adc14a494d8286041a4a5c007129309dc22b802f082d0db61b687390599117e27783f088a3117c228804e928f13d422f83f090cb146c46b406190ca0182444c54707a5166e2cd85471111251607280949283001c167826108c205bc068455584460cc42aa493d9fb22072462c417118a0f4a49bc4e508020fba49ac4590f6615da499c00708ae09dc20c85ad0b6e06dc0dd8473087924c616e8900925f0b747e6492d882e0f9420c492b800e20aa493c6ad08230e5c23c43e5882208bc1f284a2924b0b843b6492387fe13941f7492185ca05ea48fc0f901e6384a487c0fb121d247607d80f31bf5246e0798df4923303ec0798e22922f03ec797491581f63782488c0fb1221243607d890c910f40142cb8886922303cc71c490f81e603e470c490d81e6364a485c0f31c3524264678fed0c651e8e3ae87a292070dcc112482b859e098422e882a92031e343d5888691ff12dc31948fd89ba0b8411548f98a8e105a47bc31b059923d637882df1cf123ce12089908127039404948f185de07b2474c7d50fd6014a472c0f31b29238e0a0810691c309643cd48df81e637fa46ec3f707b5236e1708a689013081c40448d781ca001c00188d691b30d3411248d782e20ca6194806091ab16742d4846482bb057402e48d389ae0f7a468c4d71fee18ca0afc24102bd233e26b83dc919b096c0f6415d82b2057429280609197145426248c98b3a169c27e48c784660892218c431009e112c20c48c588aa10c238bc0930e2e026a461c0070006100c03148c1836e06ec04948bd840a079a45cc75d020d22de1018042916b0be40f3436d86da0d941c146d78dde1b5a457cfcf093122b61c9803a914b0eac1dc8203114922ae1cd86a891070e2c02144318862220a454c3f707b9229e0f6834903d1228e1c5838d0871078620b81bf03c113362ce859f0999228600d81ea822727444a6810f11b904460888951021a2392088c1130222233244cc4691132106a44ec15b11c5226e1cc81aa85730ae469882b31ac922662ae84cc912f137c1ff886a905b0e6c14e41238712048c416489584b610aa15cc2b5057234a213bc457082e09dc20c489385c61db2448c02707fe139c1f7488f8aba15941e94427884e103a226c44d08621062029c3df00a61272446c34d061d028e2a0809f0146105a445c01d08060fba364c34b0d91132e27c802707dd132626585a7099122261a886ea910f0a640ee812f866204ba442c2d90d590cf611c833c910710cc027488187ca105a43fc23304a2088a398c38b0e6121ce00088728c73177c31c43bd877a10e20fcc00f03f105a61898168832f0b4c0cb43c1878210e20b8c00f02e1) (ReplayFast.packedGroup 6 0x18824d5c0f90ba6172c6e085cf09ae1ecc40e810b126226ac6d9876702162834492880d1b4d28364068daa9357002c06c8dea8f67402c7ec88cf07a218ca3b3c5e1000e233412d822703d20d261a283488ae315c480289aa898b1aec3d984c50a3a16bc3b3846f8bee0a3423749f9820e27e24cdc4d505be266c24c4a0b8b963b72503c1070b963d5a3bcc5fd0ef128162e58e6292571814495490789aa241a501c5cb1db127fe2ed861493fb193435d867c93f7172c77a480d8bb620323c1c64d0f052106170884093f3172c6ec49f784221f024fac659136b175c43449798bb6081c1d745a38b4609e206dc5a301b5041e24985d9020d166e2cd899092db1c0436a437d89b20df2083c0f9020d0abe2e98e5e820f041c0a385cb055e3c4a410c5cb10410abe2e58bef000e0abc4b68efd126a358c0348cff0aa21ed24b6c5cb055e1ed42e58bef0aa201ac67f42af81e6386c26c86050bfe180c77e8f0f1e2a24f417182ae90cb173c2e98e66820f03e40a385cb1b82051c2e581071dfa21a432688218b9e3c42083c4b5028e172c3e3810b0016059478a80070a5a01b403580791ac633fc3f0892310ca1d7465681430b9e041c78882ab0f091f1e2e5890a8f6b174c73142af8ba60aba307cf150c023bf2208c7c30ed90e962e58dc08713162413a437f8c9a1aec208437d85c624f21b0c6530b8d0cd64da8e0c855f001c0018bef1d66185473141478ba6172c0a382af1b02176419a42af80da01a47ae8605055d0cd62e581471d2e31240038003126a3d740358d1d0b9e08dc28488bf12f23dba158c55504490abe6248e970aa234720acc2ab03de3eda0a3c36102b2051c30787c70ba612d40a289bc84df355c81b8d52828b0b7426c84990fc61fac81e8f81102a165c3d881190b32076c34b87ef0ffe06b41be8145015a09bc391838905620e920a3c5d3028e0564499414782b20d8414885cb0bce1f1c085896d0c1e12d42e989bd05c2136437884990fc61fac81e88150b2e1ffc14a82af05621a5c34a837f0232051c30b88210f6a0cd43808ea093e7172c6a749f18b963a9a3e3c5d302b21f1a4f7c5d313db172c2e78ea293d7173c4a849db8ba626f62e58ea4935f173c75549878b963692499c5cb1ca11f1e2e587c69187174c0798df08f8f03cc6fe460f82b2172c2e98da482b317640ac83610b96001c0018605126a24cc4ed810b0c1e12d44619005135e261c3e38f77125e36224c3cbd11ab615444c3460f82b2181400389351266276c2e589bd05ba37a4696824713aa0cc4307806919a926f64de89db86c2056449989db01e6181400389350b9638fc7218d3d05be3f346ca90051185276e07985cb1c1a26be1b089ae93970b7c7e649bd82160d8414885cb101a36ca4d9cfd503a123b60798e44918712d400387c98fd61f2403c84990a52133c1e983ef083e0fcc1ea41598bb226cc1b085cb0006230c4ed84b50f8e3d8c00189b31186276c25a87c705ba272c148836102160c2c0ac47c789b21f1c24c4159821612d41b085cb000631844de8121028601b40358d891a4608dc28488bf03a6056410588ed12ea0b2c26449db93b6172c6ee49db918626cc1b089da8f8f0b743e349db93d6173c26c82dd037a172c005806d00d634b44a08de9127a37bc301903713b524f6296876d127a12724f5c5cb1bd9230e4d989cb06c2172c46184b51db60b8426c84990fc6048481e8ca513cf050c08c48c39396230a4f0c0f31c6126ce2ec89b2937b172c0908cc49367273c4d985cf01e606f42e5800b1c8226f481b8e4493b303cc72149b3837a0a444d949d78b9638c24b3c5cb1d99230e2e58db28243259c44582110242230a4e5c5e706c226e607989af85222036003800310191abe10081ce86c30d842f186af0b96173c7b788818c9a21a21b0c9b90016178c35788810b96272c1b085d30b9e32644d78ea29397172c00382770ba62eaa4dcc1bd0bc61abc2e5800710d2181449a864d0b9e276c4d0c0691b0d261e0348cf8926717f4499494b8bfa252a3c2c64d09891abe3578785122b172c4d046af8f0a27642e585e3137224544c380071d9e0b744e585cf1ede19344d786bb1246330420884c50286133c15586ae9397178c2e5800b0bfe272a3c2c9d70f0a174c4eec5cb1d19275e4eb878512ba26e408585e30b960d844ee89e686c3001c2f18923122a12d44dc82910b96050c1b084c9007e227415982b71d45275e3c289d6913b042c01681431139275e2e5806d1282174c6a74361800e178c4918915096a193435d84c508220aac267810706c212624bbc007000618543cf82010b6e073c05f874691732b6430a47859372042c2f185cb0f0a22e44b38cbc9173178c4dc810b0f0a172c003806d00d6173c491896715a6321463e8cc3046e142445f864d12ee13123c2c9b9122a178c4eb84b50b96001c0a187851d9a0b7449185cf1ec2193426282ab13c11e1648a84b51372050c4ae85e313ae172c003800300d627ac16e85cf124622e411b88bf03a607bc15581db020e1d743c248b9896a3494690852d0c9a131445c807893d712d40018edd19f214b411b807903a622e63f082ab1171275e08589d693d3174c72849e78ba632624f2c2ab13c7050c4f0c2950f471e8c08349df8ba63a2a4d0c5d31d2d24564d085cb122927764d785cf0ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d206bc1230bf6173c2e585d30c260ccc09180d7020e183c25a86190bb6276426a84990fc63e447bf89b9001625440c188de8c33183c25a81070b9e172c2e986130666048c06b800b0006276426a84990fc63e4430c83351efe26a40c18ed88c33002c4a881831efe237a083c5cb020e048c4f04107820e048c2fdc5cb057b255407a890a820f041c14880d70c02002c00380030c32190c2fd82bc8c330ccc083860f096a048c00185cb0c320cd44e646198016035c30081230b9606b44ec433382460cca083c0d70c02048c00581070ba6176c82989ea820f041c09188c2820f041c30780d70c0212d4091800b0ba606b44cd89988c1f048c4e744c78c06131a2fdc9ff0402176c2b783b503a2414c1684107820e16ce2e985118b963a02287d0050fde1d9c7f444d19fda0f72254c31104b2038c1d78223068e08141c0449789aa0fd616f833f910e23a215ec00b101a176c45841238b660af425a890907ee0cfc31987e31f22048c26b80d70d96173c2e985cb07ea17ec30780f91efe3c3a1fac2bd096a16cc06b81230c661f8c7c8833f0fd6184c2e585d30b9e234440a8f81207a03e408586d307ea1b3c72343f5887e135c00583f51efe01ac78884a9030626721facf031e02166417181830d2e186477f433f8b660af425a80d711a210fc3e342bd8246172c07c8dc082470a442d984d70216173c15e84b511a2242431983f307ea0fdc3f187eb1fb2125c2e985cb1f2240f440a85970246134419f412385c21a5c34a829502360c5405781230c2d0af62d984d70b9e184c148810b0e06174c3d989770f56207417087ff0d2a0a5418a8353057a40ec41186170a22143c48446798c022222268c4d10cf11f1e30088f88e0716cc06b82dd0f661e343d581dd05320904198897e8c2b03e477c45b3820e16cc2e580f91de916ce06b8107000e000c24989f9096a184c2e985cb0b9e1c0c763861509b20b8424c87e30fd620542cb8695052a1acc15585db000e000c4d5864f0dea16cc4ff8e808e07172c30989f9096a041c0a28f548c27035c30186128c1f000c746860f1ec227dc65e46d38016176c2e390530cba20347334615986227fc7434613801606b223dc6830cfa0aac359829514ba1a520b2c5e502c906b62eb903881af06b406b85cb11d90cd626a86d309321f8c3f58f810b2e1d9c3f740d7835a035c07c85cb1e29035e08581ad000e000c19a847b096a242424b83f307ee184c2dd85d301ad184e19a847b096a24241fb83f3092e135c08581ad01f2041c00380030926174c06b85cf0bb6042c00580070006396476f8ca701b208442808ee106161e3c03182e10fb2285a23dc1ad13a50f3e34a83f30d6617da06bc0d7079e184c65043cf83fe2b8430a40d79cb2329c10880d700c50cd650381ad81f206b43e3847b066a06b447287030b96278429680790fc61f947c887df1012110c1e748098bfe26c21e7c3db079e103a3b3c2ab052626ca381c60506691b4e26a88af1fd10cd623d80f30b9e172c2e981ad11ca12d407c800b1c82036438189990da6266c71f85d506691c0e4068e0d1336390a369c00b0b96174c2e78e4101b2001c4cc84d51336126470687e30bb63e4440a88a90eda2024645433581e60cd223dc1ad0667041c2e580f31c5d06b647284b508f618cc3f18f9109ae06b419980f90da63dfc2e586051df91b4e0d6833301f2172c2ff8f0e88f711ec0d6c33311ca03e40d684970ba612d431987e31f22135c08586d30b9613462dd800700061c0c0358f7f09a233e476b8bd112c91c0e30285bb000e000c2688ecc8da712d431987e31f22135c2e586798c5e3dfc2ff8ea08c5f18147464497896a18cc3f585970fc63e0481e8f9109ae001c00182dd07ba07740ed8119052a046c46883f307ee090405881ef02820aac1598193087e018c0e880d118fd06b619980f90ba606b424b426385fe098c0f644978216172c24b44c58c0a39f224bc5bb020e001c0018ec709a23a020d8c6051e9106b619988e5096a05142e785cb05ba041c7a985c10b76041c24986050bfe3d542628f49055614b414a8fcf00f104560d681b102290cce24b88e5096a174c199810b01f2002c33c85cb0b9e242478883f307ee036431786cf901a3aca317c0070006323c317898e8cf3125c47284b50c661f8c7c888151f0240f43f584d70ba60ccc07c800b07ba23441f983f7087e172c2e78f1101b212a400580d900061b3c6568f0f042217540e885f70cf2171a367c8931e2512a60038e690ae21ec42cc89391a89125e199847b81f2041c4fd433391ca12d407c85d30b96173c3b384d70c661ecc46889090fc61f843d5881d08e20fcc1e783f507ee40f423d8333067f042c49888b9141a3b6a199c2e1067e1a5c14a811902360ccc39187030da61b3c07f80af0336125c2544a0d800e000c4068a0c9173002c06c800700063b642f288b88ecf173c2e585d311ca12d407c81071426042c0058f531422036426c84990fc620544928ec7101a1d9c7414a138b9e172c47284b5020e0514508c00b1ea603647aa4a0d8c5e327a45cca0d03fe22e2506c613193926ae7648e85185a18524bbca0d1b6d23964fc80f90ba6172c2e78dc111ca135c3d989ab0f1a1eac40e8976941f14b422182d492ef16ec00185ff1bd636946f489251bda25dc6d9862185ba) (ReplayFast.packedGroup 6 0xce32b85e310d100be01780330b6e16b433d843c806701bc0198af680df16b42db802f00de10f20dac0110aad00ce0dd81b708e61d52017ca15006600bc0da81b710e205e407d80d7186d00ce50a83bb036a06dc1da83bf075a00bc0358179006603ec06b87f0942b285460281b5036e00bc035817900662bda50ac02f10e1281e3808a208cf7281c33d4a1384b615ca508c65110d1283621f8780940f06ec0db847293f3195435649f7878e17643ca49eb8bc63f4a4f0c65d069a0aa24ecc34d0ebd274e2ff8ff4939f40040ee49cd81e622824e1c3c90bfa177480b461f8c3e17c206ec0290bce0372019c1bb036e00ca4dcc65905491e663298798933b07f415f899d03a126ce2c384fe8f230b1c3c849b18cbe03f41c788f6843f087c1ee48b58bca22d24d5c1eb04fe07b24d4c2450c160e14139499f8a361484234499d8002000c0f585bd0549266e14580f0907b0e4c1c683a9074e0b5c16686530551203e14d880e8f731ee441e4491860a0c242f281e881db1244076499986e608824c7c237044108261188209039d262e1a28226814b194c16380a492ef179c0ff494f86de0152297c36f0a5d0e1626088c483370e140cd48838636220a3d1c4b7056e1e8c4a7470d84a61c32456c31b099622b4810426584ca18ea4b1c303004a07aa4a0c9410019044e32982a68223044408949558aba160c027425584aa080c0f3425184be09424a8c5ff0bc2108c31a45a58b4a11b24a4c6050682095c11349478cbe03f420e41e1911e0782241c4830c5220ba4a1c6050445105616381cc817703f40b584f305f61e5c346841501751c0e1268702926f009c13b46718ebe19c41874903920605da3f4c7e91d723afc25b8dae8fd324dc3f48db0926f12ec25a8ed2926b0c9409a4923850e021411f490b8baa18f247cc0f902ee23de1ca82a891e308d416182250b82074c00182a68e0707ec38148d98cb20aa2381c23111b216ec38148ed86960882472c659204503b614780ec91bf0d041a6827a91b308c41268222919b001c0008653058e0a94052c0a5054d2316328841c91870e4c1418042817f08040e881cd000202fc3cf44e7804e139c0b08134917316f42dd83d3083a106c2b281e18a2a078245bc55d0a2a15fc02748a58cfe1ab41b788f6901b0c6c190867e8f430ff43d085f08b37090432045558b96345219fc5cb18f909be2cd87c6811f023c0a2c605067d023e30285cf011e0b742aa8237028a09bc1e485cb1ea6345438480691eaa20346bd47c98ada10f2137c08f0bbe115c16e8555018640941a782371fb214a42af849d087a133c24383e8828b09bc1e485cb0b9e3d4c06c8f55028a3762137c08f05ba0f242aa82370b9e172c0c481bd05ba07d41378fcd00d21e2c690877b01b21764691905309b21db44e1426f9b0e176408e8d89028a34b20facd8500d2347a061c78d0f562252047c40b0ba60a7c19f85d3011e102c14f408f8ba6030c000808f12921442047c5d30a22030c000808f096a176445287c8831317640c4408f8b9e030c00082dd01ae0f242ec818904de155445b806903ea14a41e9808f199922de1e480691b56036430d8b67086233c2137c26f1a5d051625a81448187102c06185d3053d030e0ea80c3067f135c16e833e914b0b748028597112b262c0ee48918bae267a2cdc6030b350dee2ef837a9117176c4524873800621ca0ffc01b03fd04862ec8120905717f441540a38c02028a131c5e504c5099e01082668d1f0f2c34747b18046251a394c5e3126d1c8e2f088cc8c37176449145a38bfe2252265c60311b105c600b8170898b1764448444d8bfa11321dbc5d911150de62f184ca80e301c41db41f38646085a061c5d3116e00b420580c303e60a7e2e5862e83e7035c450802303e6115c20b85290792172c2e78d4f03ea3a8c3848ea483eb13642b8829e83e7035c45080230b963a8416e85550b9e00b41e480d704de091c49789d50f1a1e243c58331095e136c7ec86d10f521dfc08a829504fa09ac1a9837907520d741cc821702fe14a424e807909360f4426281f31286043c01e41f383ea07cc57844c58e521c8c30d426f85ba354c2ec80d904de355426c876d103a207c26d8fd90b2e1ec424e88b1053110c6218853d1189030e205810b01ae1314450802b0186168c22e8261059e1754812834f06ae10ac1118173051208fc04480ce8b473a2416e83c902160a442498e830b9e3a1406c850106163a1c26c87010b462882061c5470f8e0d44061817e916f22dc2e985b3003a221a02dc3ff00b522de06b88a0916314a4198819302fd22be294817e8863231429a843091430f240064893804200342df85c3069122261e38fa682b3074c0ac81ce910f172c64c488584b617840f4434990060ebc07183330691190e30083c90c8509461288042862300a41888962866717940108259062223c4199480d859e117419890250a5221022aac6050aaa0e0a404c4030bed1f662e58f528f9b147434247b3891a1f323b3c5db075e00841888263040a22da381c1cd0c0e073a369c5db0e42222c20182070b0e17dc28c84fe8d9f0f242ed86898c02414a30cc5db040e2282254c0210c06176c2544613842200440e8460f8bae1c84201899e8bf7133c4424333875e096413183a0831311640118688824711640c441078046)) (q (ReplayFast.packedGroup 6 0x4410448f1866e23c2263c013098d07fe00881fe87030c741c047f388c21fca534c65714d128ee28e8a3a877f03d41df407b8bb601ea132c5e104c91ec62f187b08e530074394487f8bfe21fa116c07104591bd632786f486e31aec326867d06e226322c4c6ad0b121aa2563c5cd1a8d2b1675d85cd1c912b0e77485cd1cb52a261708ec08fe32a243f8458b8d621aa44648a890b1614640274abf8bc22afa560c9710ecd2afe003872304b6284c2ff81e90ec60e041134abd8b9a35ba55dc5cd1b992ae600380031d6e19ec7374ab7800e000c33d4ab581ae373a04bc281012e09aa559c5870b1218f2558cea11d1a110c74048c18196118c4604957842a123a202c405009d011e4ab8ef7008e3972373c6e71d412abe24085f4955b39fc2e98f189553293474e4a2b94562aa476584d71da92aa626c84dd1d892a9e71e82df1c31255e4ab82b3056a376a4abc9571b3d2a9678385cd1cc12a8e70985cb1c352a8670985d31be529362e98f349183114c02746e98b122302248c6e90b061b8a14dc36507160a6c45c8a4d09212a7e2af857f009d2a762e98e1e93b337ec2e98e22911b2764456888c94a30d2c3208a5104490bfe01381de85df0bfc177804295370b0416280429533003c444445f8046178c22f4a97804609da54ac65708352a4e30285508fe7008c3f94a91878e00a40a3800c951f0ec411c8a5685130a243a3444b8a8623ec1fc85c108aa112c20e841b147e14542b4804e8de70b7c0ed456b844a1b942b586f2870f174c67140c1879603841a88991001a05fc0608399070d12ee25d8d971c4e12d471d44bb951e364c25d8e22951f12dc2598d90951b0e540214a17942e0732545cda31bca0ad46df475f81ee009432f82f70ebe0a92544c5a10b5e13f2543c0010b021614068475f8e721d7a4d5c6ad0d520e444d64739935607b439c8a36950b0be483d49b387de26cc1f64a838b1e031c44d486b947a0ddc1b48054825b009c2f3812d10d52a060f88a2294ff135424c4a7d80220f1c00e800c94f7172c2e78cc294f332642e48c9c84c700841314a7787160e540bb4a75946e0e640bb4a738bca07f417781e694e303f401748078cb60f2c4034a6f861a07ec0214a6d86120e9c1684a6b8b9e3dd24cec2e713390afe15f803a94c719745314a6980060004533c5e309de20ee20d875588d20fc40ef85810aba08f4027435b8cae13bc44c41858fd207c42ac416986ca1d5207fc0ff06b605a441d818494cb148c18c497b8bb217dc4bd85f2912309fc1dc83ab0c060e8233fc6bb0c9a175c49383e11121159e35d864d131a159c33f49818bae2602531c34d14bf0a9c52f82a88f8b1d443e287fe94c305fc0bc83690a9d297e18d877f07060d7401d493b8bce24ea295c52b04a215ca52ec0511336034252dc4830bf128fe0bc8a3f02f9206631b8a45013904c6098817e81c320642a2821d06a203840be4a57844a088c1a2833b14ad29661a882ce8ab7151c2ad4a57849a010a43ec87d03c2251a52ac75109ba1f443bd8924817703d405d42a185520a842e080670449294e17b843894a303e415380a70075293e32e907b115a1b22526c28d14970c740214a498b5e1464435846c948f16042354a45873609ea521c19f019129060f882df144521be28b804e87030e2c1c0485787960f2433ac5830a9104de004800b0b1e161c09b402f805e1e62334c3670ccf0d1c02146178c2e2144334886e8c2f19d43338856862b0c5430b4a3f871e06aa51ec1b903ed28ee2b28487009d022624580889473003c0a68373012928de1b2838d008528d630287c71322151c1a88474933712144cd4a3387660e9c11282210bfe09aa447c8b7037e13c4013873108b21154233888f0b49236e46d87fe945f148c240804e943b28747334a2d833e04d2515ce091c2213547054a299cd2289e2e68f12944b287c7014a2385663eda50fc5d31c5128762e78e5a8ab315647388e9b0976368a3dcc5cb1b71199618a86650cd21ee21bcc40306f1286e1b3817c8e6b1cd47284a198ba63c9250bc3b307720b42251c5e70946077c2c0804e82c304dc09f852102c1285600f819f026d02ee05d84f3077e05cc43e49ff803e0ed24fcc5d912eb009c23e887b09e213142c081df0a66013a4b2c2dd0b23077480a811a86070c0c27c8964873b16441ce89698c0617fc14e49038676240a4b2c5e3094621ac01481ed127617bc4fc89530d552556119824d04411c663d287e30e3124de2e58e96925b0fdc48448d9800e0332052c0050b8d00be01780a4919b00bc46648c3805e25a2128c02f04a122e601788c283c300bc0f048b7805e22e2456c02f1159220e01789548fe300bc45b4755805e220a398c02f126d169601785a480b700bc02d4431805e10c233dc02f13fd0ef601783bc8bd700bc4ba45b9805e25922a8c02f0aa10f9601783e48b6f00bc4964451805e1142051c02f014509de0178276847700bc11d45ad805e1cc2282c02f0a0915de01785ea891f00bc2474101805e04022abc02f0b710e8601783a0870300bc1c04553805e154a239c02f0aed0f0601783c0807700bc01d4077805e01da033c02f00cd013e017804e808700bc02143bf85f62362044c08905a50eee0d28812876b067c1d183ad826e058618f81608377179480b41b78bc61a9a037c65b0881) (ReplayFast.packedGroup 6 0x17943bb84ef094611a2075c543116d028629a8416806f1cc401b405b85ca0e0a01bc3c90bfa2bfc075803708ae409413b83e50bbe0d3c02d83e90abe124c2bc8af91296228400e83bd0b9e028408b8457204a0d3c1de85fd152e0f2406c86d91aba01a467d40a181d609dc05083c90bfa00dc1f2808f030e03644104187879217f457f80eb08ae409413b83e50bbe0d3c02d83e90abe124c2bc8af91296228400e83bd022f160c27f81870912192428c8117087909de22b853d2049028601b80a108ae40941a7855f01d6124c2ef85fd152e0f242e7827700d234fc29e805b01b2218c1f4427788ae40941a7855f0bfa0f2466f80d9087a12242c140a195f2252c450801d0bbe115c2fe8431104a409429e83e515fe0d3c2bc887f077a03ac24983c901420fcc1f4851909ca045e2dc844c814300dc22b90250a520d3c20f80eb014212d44e840a189363f8c1ea409d8142389203acf3f0b9a39ea01bc4570bbe17f41e48075083214d401b843d0912121c04e85830d3e0fa201bc0371c4a16e4050c5cd1be900de44f80eb0bbe115c2fe843100ea106429e852904ee00742db805b0db20fa42678519093a1fac01b8ca30ae232e201bc57d0fc612ac81e80a1006e36ba050c7e31f0240f4255896b1ba600de0a180370142045a44fca971ade16e45634819893a3fac4f347a7887a1062075c45701d601d236cc4570bbe17f429e843100b62b5a12fc5cb139103ae22b85fd0832157c07583e50b42097c2dc843c87cb115c2fe84190e622a5c320889b0db1097e12f83e5122903ae22b85fd0832157c12f83e501d6168421e85b9122903ae2fe84570b6e097c1f280eb0d4b172c767444d8b8e17dc330821706461a12075c0eb0e62097c1f280ef8b9638e2075c4570bfa106402d855f04be0f9454b80eb0b963602075c25f07ca20643d384db0bbe115c1f484cf05ba046c2ef845707d209dc00e85fd08321cc41f28a97015e0284077843d01d616bc244889f0d4a13fa077c277003a1cc42fe84570b6e2a5c226843110fe1394077830b113d206622b85fd08321cc412f83e512962a5c3d587a705ba0a6419883830efe226c58147a78b963c1a2c1caff08ae177c2fe8637013a160c52246d78b963c4212fc3e504bd14c629c853084bf097c3988e2284bf097c1f2c4570bfa106422b85df07ca0fa403a853900b50f9657f84570bbe17f427784eb09be01d454f84891031097e22b807508ae2c041f28eb915fe3cdc2948f2f1296177c2fe83c904be064c36c8ee70dae0cc458183828db3252c0ba834b16051b5e16e82990f4a1e9c7c088350db21b5c37f8f330c7a036412085991e69097e22b83e51d7214f4085894b0bbe2a5c12f833106963b9c16e82990f4a40f457d811a84bf0e0c3bf825f03562c0e17281769603115c2fe841895ff115c3e34afb899e2bea3e1c2e30b321f0c34b4afd8b9617242e68e7695f7016c1f44af9800209da57bc3ff009d160e22b858300e9021e1c9838b07560e9c04341fb83f607f40214af58596010a51cc0e514712bce1a08042849f3b0c2968eb88077093c12e803b146e0892578c24d066e010a28fc51f0491128e01484a295df13dc2c090668feb077421f87f4928f133c1d148e585f2239400487228a5f251c07d830f0a5e05f2576c445023d257e0a081348e731354474471989ae046a37ec00f11411a2639c82a48c7f007c0684591878e416a2bdc323146d122e11c8a3282e70dd42bd40eb891603aa058c51709f902263ba863f08ba0b3c13081730ae6022406740ad815a1644058822a815b02b43ea80af07bd02b680280ad03b90b9e17380428ceb059c0bb817f0ac619d21fac4d50e4d04be22d804e8187030c07d895e81b70b7c09740c381b6175c73c80f901b6396c07986890dfa176c2eb85d507ea3a0c7258d9f1bee0b7c2de826f01863a2426d89250232205438c43f58bb6036c72480f30d121bf42dd83f4825f07740978fe892bf39c406dc5bd0b761a2406b891d021617542eb85db12be03ec73f8e991c9e140426e82e301f23984185826f1d3e2954380843f1442036c20b4aeb81ae24da4f6c5cb1bf91a2634486050bb226f400585c70ca227b45754ae38b9e3a6a4dec9371ce124464de8e788d13035c003891b0bb211cc06b80f91cb636742ec840b12221a2473c8ae315d739dc2e48e728d13035c26c82e10de239dc3448e7b15d3249440e881515cf136c572c71902312b8e2ec8689000e09dc33f468980161a22570c2dd05c2395a56fc8d715bb146c0b84adb81e6389256cc0f31c512446003891095130b74544438f871e0322488ce7504ee39ba2f8c0d7122111be23785f08a6314c4027476b8d76260435683970ed51a962f183e90d4a41da56bc4e507d11ce639c82a889cf009c273813e95a7046480a81dc95a325fc19e81008947157411e84a2959f1aec2eb87470bee29d6246840894bb007c52e4a49875629d21e1c5610785223e07b888e81831514060444b81f6112a291c523149129be18e8a6e94db0c6c53649ff81e627fa1ddc5a107752506011894085370c6c14d44a38052128a3bcc3c90ef123e61a188f8959b03e483e40e1800603824c0c64d13012b2e2ed876292ef00444bb43cd81f20f3250ac0f314292b2600585c6901f0e2c407470d80421c324a8c24d12a109562ed82548413))) (q (q (ReplayFast.packedGroup 6 0x7920d7c1af02621b6c06b800b0c0606b456888af06a2264416782410b9a107c2218f38883f035c136874115b106be09886db01ae002c079899104822aec15986030ba206bc15ec2dd0cdd06be70f841f1c4d04c656886db001622bc0d78603035a0af4098890f01f60d442bc8f0d059e1e3426e898d1e1104c615e8603035e1b6c00580fb02623bca15ec0f90db506be0d786db01f21b620d7c6db0016180c0d680d712de0af430a84d701f20d444c88241035e3bba30ac2bd0db6002c301841f12de06b430a83511662264215ec6db0b9a0af2598c4d916612cee77e85cb1dc92cce0a18ad2966309040d74a9988861d0254aca411ea91b6e36d8b33043a08a44c8824116720acc2e985cd196607c40ec900703851b6e59988af008a1b6c2e985d10b9a3cea36dc0c114322be41a882cf0c06264454c89e30c9e09042e985cd1e72110c13687411c4a2a541bb8b310dc61b6c4fe4b398b9a174c6e64b3783de2cd60cc87b30e8d2cce5278a9e966303044c883510c060ddc598853711952cc60cf8a15120605440804a998e422a6406389030af90fb62ec84eb07d92cbe0f78ace90d728f42b4886a8503067c1404b2d8382076a1bccd0519b20de468846498c9208fa595c5cd0ba63ce2568c0451433173450c46678c9e0792144c4d509ae38a2109c21305110cf619e866715a115e63018991035a09042bc4b2980da3b92588c06d161b01a468349c98b9a3312457c5d3157a0114400c5d300da2c322a2c5d3162103860c988ae81830d441e585451002038406046d98ba21b62098c41f13910306060813100191b8e2eb86e2964f135c0564b259abe2c8e2e58d62964334dc2e58d3c963f3d2c4fc8e32963b172c6564b1b899e05860b08468904b13bc3bb835b08d216bc52388249633174471340dba00a165c06d4b1789ba0b8c11549fb93f63b8a4b5c5d90d1d1eee815896a8dc71aec4c087bb0d510f0e1e186e28333175c0cc430185b20bc418082b10466010a58ac5d315792c4e2e685d11ec122a632e88a8962317346854b0f8ba23cea586c5cd1e492c2e2e88f28946b172c68e48c78b963a822d8c5b108d9164e00b8088808b05cc33c87c70a8e01141a88991043a031c048817a8867135c16e80ac808b0754022408d83ee023451e40458cf210cc2a387c70c020cf41a88991008a231c2c9863104d5156e33c855b01220872372c0d7123509b616e84d704d905ce2a38351132208740b98a3507361b92584c06919f92c1e4f68df4960b1444736474d8e9a353a581c037004e37fa580cd49006e354257fcce7006e33ba029cfd92016135402948659cd2036443240c381862b2257cc5d315ef17347974ad78ba62b1e2e68e24953f174c2e68ee8952f174c54ac5cd1e7929162e68f788b3317346b145798b323c3204bc0970445100620085af0bb215e41db46a38ba617446b942a38d460a8a4f1c5d30b9a3c6a4f0c5d31e3d27462e985d11e391bf600e86fc9393174478549a580321bf22b9c2610ae506be17185990f1616f42dd87e7035d265e4d287711219199633286929013091c16d474b80321dca337c9b703b90d2657882a085fb0ebc1a4880304b20bb417e83a08bdb136421d42538042094c3a54483840e01ec2018721090617d2133c7f304ce17b43374795840e20221fec65d15921e521f6c04f07fa0fb2466c4ef0cae2334003837e915322a44f0498da0163dfa315c65913560aa205ec6bb0c9a263432681e5017a13e43158980931b02f427c892692970acc14a42fb877e0bec4d548cd89de1dac3bb47958f2a2782456c443023d204640a881082cf059c068412989e204a21aac3550f111e56456800b0f2922b632e88a8902320443aa48a9869a22b415343ed80460fb41f7479b89b2115a2bdc5e512c61e6c3cb83bf040615ea44fc7e10eba2532422c2ab108a18ca43dc9970fa1115e22b876c8c4719343a386bb03ca0a0c311897a90eb196417c868890df1354454486389b20b8c4f3901512d52116258898c8fef186c3c2479f84020b1c4668415061e08643cf478786e20b344c647559f223e041ee87f703b5101626084048af3146423741298ca203dc013875502510fb62bc83ec8c7303f432f84f1004e1d5443d41178cae045a216c34b077d0f4e1e981bf0c710ca60ed878d095e136c216878713cd017e194805e8e6741240214731893e232a374c2df05ba38d2370c1330d6b1ad435346d98ba63bb234fc57f10dd16360d280ca8b0731f46598429197915f6396817e8af3137c228424f849e3ada2b8ce5d0ba63b8a29ac2dd0a6109d62c682748a63400c0ed44878ba63b92227c657083a078454a444b81ae172c0a38f06875b13c407b8027027d0dd61ba860b10e10e4624388fa853b0e4414e410381f6040c47d436b86d62112097c44f025d0c5e2a188fb07f20c5c22542498a3a145c124413f875a04fa292c0f7003e05820cac01f032913fe2af856508cd1336292815a8957106c23386510999128e16e89e2890f170420e428d851a17b43a7877c81070ff4298804f07f203ec04140eb81f603aa225c4590895115e40e84db13cd113630187330dd21b8220fc5d920a5105e77887011dd50fa62cb87fe850307dc13880cb050221d21f2c87b09e216f483342778d6a162a0efc5e708d2128c20d41878bb2077c57b83ee822f) (ReplayFast.packedGroup 6 0x77e0198a9e815f03ac0ef404f806602fc1574033806600fc0018001017e02bc747804f022e37fa027c0bf1d1e042c2a1831701d61814027847283bf150c18b81df0b8216dc027c1bf08aa013a057cb2b006700cc36d8b15006700fc5348003015e00cc11780a305ca1d0c17f81171c050bfe123800300020b7c4e587890f161b443bd82db0eda10fc26783eb07e216ec2de88b7083211a429c8a3a85cb0b9408b8df085cb179c1c28b06845f00cc00180bf1bf2176417f4033800608bc05183e70e860b9401943e7845e0f9c72485cf0c0a03ac72a865101490f9e2f3886907cb1944396422f817e2b6a057c0af15fa2b5c08bc5d9070902be08b8247007e22bc0ea8a69021624bc16e830b0f121b4457282bb13aa0cc430282b10efe09f4135839907362a5c38082db015e256a08bc76f045e045c2f38ad7070b25d42e0854307c908be08b80bf045e02fc2f38b0a822f045c3b7404f947e15b42d2804f09be119a117c5d31d6d045e08b8ae483bf0c5c2a181df108610742758413147608ba08bc5e70216045c43442bb8ba6250215aceeb0ba6399202dca9f1a8900fe01f805b1641044612385430eee39a438087c3104a133c328841a80b72a7c01fcb0f15e225ac01f805b1ca604446ff8b030569044607d83d71602181416e810b056201a457f8543062e1e040488455147d016e02d8110856b03dc450405b80b60ad415d80fb05ca03ac450802716310b9612380bf02160b742e5862f13aa0cc42a1878102fe115444d8226857724cc15ace4901f600cc5928df48067091c49787890da218140198e79141a0b6a02dce5901f6016c5928e0480b724bc3c587a90a860c5c3bb8eaf0ffe0cc402d817c807f00fc24985d30b9a245a088c74d0c0a0aea01fc5d315e203ac4508027007e17445088e26807f2bc445085430eee2c3c013830b01d60c5c302902510d206fc1f384550ca20e142338a3f0a4200fc17289431506044415a82b31ba12c9601388a09643281472d4a6594ca17ca58cc8690ca222e2587caf101f600a445042af855e3b9257ec5d3017e176457e4b0b8ba62bf6710812916152bc605f8adb15cb02fc50c4adb93ba39ba55dcd6b14fb172c6bf49d793ae3882535c5c91d7513c627883b693f329ec65985c9196d223616f8158817f2aec4fc806d164229f4446840b0f4229f401780bf00da07543d08a7d0216271c187c0fd0cbe1e64163830f071629aa53ec06d164a02fc03687a100d60b7453e8ad1802608dc0ac4abb80da271e4e38d6f0b9235ca4e3c5cb138d29f666485cb199529264df8a4894d70c341d889a91019299e2f18a6693f319444fc4a678cae25d44df4a0b9042282a528cdcd0b923742524ce270b923892523c5cb14d5282e77685c91dd10b5e05382d694072a5c4884987930e36722efc3c70bbd269e2e58f78921f01ac6634447962a1b6a1aac447048e0d544e548b9912e174c58c48979c02173c6fa48258db228723a6c6a30e99061e2d3859f09be061a396cafd0c522c3c73946298b9e174c751461f869621e4478872c854f010c16182a68a5f17fc486448d8cbe0d2c364835b0ce214bc161872b11f10d6e32f834b079a021c33841b79e26172c77740dd80261fe205fc40b0f421fcc02bc1210bb20f1c1008897005203740f4867b14d2015c4d3865f0f3e26742e3848d121e17cc05f82c31171015e01485d903d2225c02b402f8cae0f1c05a8a6909de176407e802f06b6209435f83ff0c3e06da02bc56f08fa04a41d6831900ae18a42f949a7805203742ec820103d20e4c44583090642096c4bd49978b8215423f9c7f30b96265a090c12114f9265e0368d5a92fb172c76d491d8b963562140c01f05011dae2eb876a919b19344be43758bae233217dc65905f504f609e83748e670c74399488f875229221f2c88f07c91b96372891c817b176405e43fd8c060ff24cac25715e1187e2ea861e8be317c456d45238b3e148a4c6c65714cd120e2ed848290eb179443a47318aba1cc2081c543020521f6302887c8fe30f2c121449f893e1fc2491c3731245258e2f28962826306f409848a58c9a22922b5c6030ad525be328835710760fb626f83ec809b17fc026495f94063afa4acceb10b963aca3cac5d90f2925062e68f3e8f430b4c230c06d0db50b4e0368b14822f03ec08b889700521764328848d0f421e541e580fb001a0b4c275846085a7013c1698014921f17643d042ff89e20bfc83345df8bbe409a486c3cd14a20e4c32047f380da35623b7c5d30ecb173475d456980da351a17fc2ff0ad11d0e4f88e7a8db71d0c6a7466f94163b0a30ac4f10bb20bfc23e80f70ad3291c255846a891b0c643b7820512750d5e07d835688c314ec2554385809e03ec29984670ad228fa1abc53307090b4e07d859d031a14cc51f404d8bbe0f1c4a084610fe609840118357019a088c246804d01020b4a2bcc7d11f221d9457240c181f6030229ac2d912bd0af668c85cb1a0d079626b82dd08863dfc29a87d1038226520d7c1a302fd04c636d800b0c0606b40988291035e079448680fb01e626441598aa7048219ba0f2c1e5035e1b6c0058603035a04c456888af05ba0d444c882cf048207743c689b720160acc4cb89a683cb06bc30181310db603ec4c88241083e0acc15e891903ca256220fcdd7028e372a0f2c1470cb6)) (q (ReplayFast.packedGroup 6 0x15e01181310816015c1c381f10de61e347ec806d0e8a17b46bb414b8ba62a5c0eb837902620b7c2ec83ad03e217443798a230f1a1e2c2578fd900da1ea43f782ad1a563754831843b0a0e133c26c83ef07e20fcc1ff8451007a152c25e814a875b0de416f813103ae102c02b8cbb070e013465a837d127a323426784c513fd0e1e0368c8086f3174c1bc8764870b1fac21d43798ba60de20fcc377033e2bbc0fc4379877a075c1bd840b00ae01b42e685d9152e3ce479f8d6f10060b6449e84d906f238921bdc6030cce1cb21bcc029098a15bc079819f027e139c26782d9127902fe1bb80be80ab0cec02a817885af036457141f98a92158c0bb4121833e2972030c12100c2007472f801d00c2121a00ec1210039045e2968ef0803b018400e80f3022e035c1db840300d601b467e8adf1abd045e0308116803b0184035801d078e1dcc1c38cfc822f00bc55240618242045c02b806103f239bc6d082d71d260edc15a84cf09f23a4434c8df885af015c6d084b5076e133c2e584990c5e036c3f542b5878e0ad20fcc0571431045e02b84830709018601789df1e45015e0908057003a0f1c01781470ee601ac2e985cb19d9015e0908057022e0eb403082d70d0e0f5c187806b1a26334c1bc83b70a5a0acc16e84cf14621272030c01d078e1dcc00781f90e520edc201872109ea018446b80e908d60dec39642d78e52007401783c7076e100c27c806d00d635b416b8d08875b0eb418785cd00d6342a1d6c02f00ae045c1e381f9075a0fb42e68e7b1cf237d4296837d09b2127473a87eb0bfe036a1f6c5cd1ce10eb61e381f9003a00bc03685d9076e100c4d9851b02e235ba1bac2b30fdd015e08b81210262075401783c700ae180c1db8667035a133c73b88f51b390ce6080897e822f120c19c85cb022d0ce6241812115890b5e46b8772859b12d46d542c1876e186434e8794856b1c2430742a78086095c31d42a58abe158c4a241d7805e06dc0178914836f2bdc73840838b2e143a02bceb9026239c2017c057098a020c02b802f033e0eb20c8ca1507460c7c0438306810713c402bc02f0046020c4c680fd0bc613bc1f7819114d2117c32b868f124e06dc0eb85ef00ad075e01780830bc613bc0c8868f06e906de01780230106178c27783ef0f62117c32b81910d1e249c51783c70b8e263407e872d0cae1af426084410ac21a0c16681d7074e0d944b482210d62096418240a38ba63a4a041c02f0046020c07e83c701461d4c246802f010603f432f81b684eb33dc0358eb6836f008c2f3899d0d121c342d682f3054d028e041802f036e028c1f6415b943239ba051c5d90cbe0d2c36480a302b60b5a0dbc02f004603f432f883b0b7624320d7c2c10549063e302890c830f0b8c22b415b81fa14cc19c8123831e05f2088c3610e59037667085d319ed020e09181b7005e104c15a830b0106008c091804d01ba256409085d9030e1a3c0ad8111035e3bfc70b8cab1b7a3c141718274835f04840178023030e056c2ec868f01062a8c017804d05c606bc21b8b1d082e10a44758a090286370c3808dc4882f3404681827519a106be6dc8ca9082e06ba06ec02f00460372209c12315860e262e587b48253008c2f38316824704a409181d506160e242098e430b9638a2209c083005e008c0c3812102b6048416e8ad1086e104c7b18ddf1a363cac65f8143085e23aa209c2dd15a201ac69185cb1a21048e094802f07120ad40918eda8713280c094c1290bb2028c524431784b2200c3b18087061104a601780830046061c09481d506160e24090815b08260c5c17f441385c22b44017802302421764026896b02220c5c20985cf0b9629ec5238f7b04ea37aa209c06b07d71fb4685412985c200bc0268023030e17641c48121056a1a3c0ad830b022204a42e785cb0bb2028c76c4129825236bc0d78ca287cf004c4c14389862e1cb21c2ca191c990c5e2ec80a2861f33940358e6e856b0c442dd802304b20ebc40189770ec60c244518395131e03444cd80c884eb1c040d7c14311dd048e2e58ec0810700bc01181870bb211640c481230efa1704275808282533af43808ec2822f04844f44111871209d41f840bf835e0c22051c0fb005e008c4b740338e02236a017c02f022e00bc30280330a860c5c07d8781037e154422a87c9147d00be05f8abb005e02fc05182b50bb202fc7108129055d028e2ef865105c9015e0e884ad0d820b42017c96b0066015c2ec80bf056a028c31c802f1c420c3c4df40a3856a02fc1eb838501462c7c32885cf1ecd028e1c282b512d6028c088837514cd04462ec80bf1c6a04a42e78f688147044412383e7070a0ad42ec80bf0b96028c4e587890da20b6c21f847d1c610f9e1c282b512d6176405f8e37025227121c2c2b5017e185471042b592d600cc02b80bf02160ad4017830f05ff0abc172c5cf0b963d8215ac111006602fc15a80a3017e00cc08882b505ba2b442e580691a310ad677282dd15a22c32157cf250b923ca2117cf2b03bf172c7b141118066015c05f80af92ce3ada051c5cb1df9016e0088a70809f01a4674403f8a8621f2019caf10066197c2ec8868806700cc01b80bf15b602fc0198037143100ce019805b007e00cc02781df022e37ca01fc033056a042c019803f0006000402780a303be39ac08880af1c8d) (q (ReplayFast.packedGroup 6 0x1f4c63f86b3043505b60ee86e302da1e2201ec03d01a5038643d8f7e81a724dc01840c585ae3a7201ec031140a00f401880c509ae034c30183511322038c12080e1088609b449940e193220904301835101c6393416e8965139e2b4c0c983f307ee0504481817f02ee32540b8872a81a700f401880c50b9e034c0708443141e234425a8dac81c3135c0858e910bae1aec0708e4d05ba09e63aa87a50fc6211414a40e184b2224c3b384df06e22a1c2ae854881a7135c08584870906008412c80e1087e110c41c8e9503460e1c5658308818b00f401880d3018a27b413c844309e104d61198222818b00c401e80d3018a37e470284430a5a173c7f78e01099e175c32686bb0ed6249c43384ea818b00c4062819f1206172c31485d70c9a1aec09a8227044626ac1c08b3484f32774018413584ba040417883a3135a1aa2062c031026a110c2e586291d4e139c29680c4826b0a7c01840d3807a00c409a84a90c0609e4221899101a609042378e0281a7180c1eb819f06a226444818377020214a429f8fef01a6133c18f8a1484f33a4c726818581b61f543f587af07a229fa09ac03d006201164f885cb140622b4746403d80620f24302803d026a21943028053030a01142548e46830b207417e82e0826b00f430283c90062023c09a83330b9e158209ac03d02160f5c28081730c0a0bf413c403d8062281430283c90062148401e84570093036445c403d8a6a18140cf8903007a133c1d1835d05e2010c080855b128500f6302819f12060f247cc801f11d2173c28985970a7204d402483c90c0a03640a08c9d07ee00f40c287268ac3036472a455b850e0142024c15100920404028453985b20bc414c8101131114d64ed845f1265148630282fc806300c473a450f9aa201b4747442980d633ba0ddc06919dd00c601881bb01f2396a0ddc0311ce2396c0dd8e6f115239ec50788ad1bea10b473c41bb8062396c73883c90c0a298c73d84291bea14840b28d47089206ec28745218c0a396c724850713ea39e2283c2e300a620741f744298062396c5318e7b0a0e351c22485211c92091c4fa84288a43298c73d8605004a21d4287c59b0851141e0188e5b01170f247cd8605069605d40cf81771206022c39743f989ba0b8c43d875085c339ac72382e307dd0596302834b01c5030e329890c806300c40058e71018639ec30185071cde110c37284d711a6402c49883f91c920b840b28e788a0f030c73d80451c9239cc2e486cf1ced030e0618e7088fb135c23e40c3818639bc50786e4818739cc302891b09ae36742e483011cee030c73c42a78ade176c15344f58ad6193c39d430185c22ba214bc0d91d21030e32680c284f3042c148830b15c2181426b88e9200a165c14c83310efe090412e81dd04f2395c5038e58806300c418084f51ce2351c14b806d1cdd0a5e6a3844909ae0f7c3ea9005125e39247f7852907ae181481281bf08da163c1e4852908921e0c0bf8e7706620a5a27ac301006239c427a8e6f0886283c73d860313220ccc120826d1c9113d626b860511d20ccc80285971c920b7444a44df84b21d9c19d899902f90c0601884df1ce237d473785691cde110c18084f18c060d444c8819f06ee240c294810109df3fbc1788946860339bc2218e7b0a5a3fbc267806b19ca23847248291033e0e8c18084e70e590c06481830089d7139c06c44e980da3252273c5c10b7626043b586bb073a05e405588a489c701a467544df895a00c2260c7830e5912f60348ce4895f054c2748a14895b18141e4849981b21cb2246c06919ad106630283a7076609ac21544139a9e01a467642d59aae01a467a429791d21c942cb8677052d00c62098419091a00c473c8e6f08860382018c6cb1d3a3a2c17084dd08861dc411587c50fa21ea43bd82950d2e0d4c385806d006103863e2833105aa038447e448d891a135c24182e11cf624f4737448d9d3e3a74745844314a9121e08582910616120c26b83871d2a396422182d5162e22c43e2438785c20f5c08585010e020e1c51083310ce9120e7578a0f1d2510660b98605082639c420c8e791cf611f6492805310390bf62ed82fc8827104c30184191cf205cc737844306a2264412088b31c92038c2b4446f9be22a646fc446b80d633ca0b9c55b02e5104e7388e791bea39ec4568e6f08be39240128e791ce222b4737860507ae014c40e83ef05b211ac6a38449082610a2235c80b08b6034a22bc4571bf511a62bf85490b4e13ea233cd5500d233ca22fc605092d11666a1806919c1115e3028e03092e37c21fccd9d0af2234c7bf843f0f8e39ba1c3c4dd0065040e4e587fb070d02361e58f99011a040a1c8cdf51cb639ec52a8e7883c3137424a41b9879621ac20e412f83c2106a081c3cb0a86067c530886b072102361e58543037202340c6810307f2138c097444189aa12643ac87e2885f12d46d040d3803e067c3df83a28073007c0cf805110e6034c19880390a6a0a62214c419092a39e220cce7109aa39e220bc0210ff1061e26e81868827090482743f18d8611ba1f7c4d50ed90fb616e88cf09ae15e20b6c6ff02d90efe75285c91d550eb635d89aa85f7175c17d8797077e1b0435d8828870f11244044379896a0fd2175c2d9159906be17581ae82970b843cd40578ba6052c011837903ae015c156c06d1ae9) (ReplayFast.packedGroup 6 0xa82153c08105aa0a7c0ea834b01f2019c1e380230b2a0a9c0fc8adb0e860b9c00a872d0c1e2c1c1be891085cf0d2c07c872d0466194c08982c5079a029c080830d034621ca119c34b01f2196482383cd014e0bd411942d58b7616f448642a7869603e452f85bd020d0a7e03387350102012c14f82a188c22b6a14fc29f0052179c07c83c10c0a25240ba8473049a230c5418acd12060b9a14fc34b01f20bdc529893b04ae0a82149c3e10be908ce1628a9b020208cc476428f81f218140ba864104fa09ac1ae883d1599012e12c804b0b821902139c66710490206033837b0101031e0638a60847b08f47364081807e02040178b04808b00bc02240e384b225c401080e310e625542dd81a30ec6010a11ec02f0a2102060408067028e0184302823d080210c211ec3d10b96104a0a3c2cd00c10206590823d054e01b436d823d00ce075c0408743028e09cc4c385d900462c1c39a82dd065207bc39680230cfe1aec3118747019a0a3c4bd427384e60a4c6c7837d1b550a4e583814b1221051e01181d701e6067c262813f099e13dc27c81471b3236ac16f893c828f244421d87e10eba1f9441a852d127a19ac16c82df05261e7414f88e28103051c3a1846103ae09644b8820301020a9e4438c90810300a42f382590ec625c41d788030ece222c39985eb0d1602045488d9d1bea052c73c42038bce0ebc10182a6828f00540c7840b1112051c18742739b3237c40a58e56847b019c56d8b210c0a08f421885af0e5a17641ff83f0847b0b341c3823d09c6353211ec23d059a00541398419084e115416a82fb0bc60d6c22784570a5211642ac8417093511662f1888088af21c42a78a3e889f051c25e4427847a0b3400a8273069e4094294853d05aa0bec2f1835b15f6127420bc7e308b201a47c0892f19ad09ce01389cc847b18142f3802906220db411e8015082e228473080d71cb508f630285b70782254c12683110052179c2188a8f0b4e148c11e82730d0a109c3308842884f0bbc27286aa882f005454883d1897a351a1c3cc7f00d231d21adcd271a8634cc0a182dd0f4622046a942fb88ce0bec246814b00d2333217dcd27029634ca027c04f1a950bce2c0854880ab01540bf42cd8c0a062214fcd99096a392210bc2cd1cf1039e2b1854880cf2c1401fc03f08c200fc073840b042e1cb401c80310cbe0f3417a834b014e019c3644217807200c432f804b121a16ec1a580a701fa0f2c1eb867106b60e9c1d589b104ba23e403982170bd621e4042853b019e040e232874f155d039e01c803101330f2c7cd80fd0cbe0d2c364819f014e0ddc0bb8533129e0dbc0808872807f00fc56d4067858a04044768067166900fe018803f007101fe32f85db10d1012e12c890d079a1b2447685bb05e6019c1d7403980721b9a024c41700fe067c1ac829f009602642de83ae807300e40608030807300c407d8038807b0124701403981ce00e401e806d13e5039e21382fb01ce00e401e89dd00620f2c30285cb0c52353c72880d90206280a17dc03d0bb62774018860504870f2c2e582430c51039e4f8803c807300f401c8a048133202c0cf81b90b020d6407384648073113c1e8803d00620f2c01c8099007a110c4f880310b9618a46fe8e5105ba29541c38a0280730f2c01c809980e6172c0358cec807327c41e5801f001a005422185cb19320fdc46e87cb0f9e1f443a486d10f520bec01c80991405113e01883cb0042003412c83d1007a113c03d801513e2096422185cb1bfa29545608a02889f00c41e58021001a0f4412c840b00620f5c03d807f0029109e502803c87a300f401889ef13ba0e46328821a86e71374492421b81d621a201ec031018200f42b4803101f600f410d8e5b0886102c1e5830f00e60bec6fa83731c920b74396838781f60f2c1eb84eb099e1384597853086e7096456042fb81f60f2c039816b89e605ac0cf852485c320b4113421b807a110c73d83910ad2086c72d429f803e096441c835914ba12140f485bb032d086e2058e79033e007c01880f707960f5c187877300fe392416f8e7301c217242678e77142a04fc328899e80ff067c1e581f710720d64242807f08ca14ec51e418f80da243a01ece6f006200f432b89b481a703ec2a1844e807b00f4737803107ae011630280fb0a861e040df846d0b0e12aa01ec0311cde181407d808d0f0210fc1c84031807a231c018403d80622bac069803d1152086c0c7803d0062011432c890d079a0b6417082fb13da283c14f42fb9c0a3a5475384d711a608ac3e781930fbe21e4294842685c30f5c2e58ab08437063c01e803111520bec4548044831f00f4018818f13ea298c2248605121a19043298241135e13542e784951d59063e01e8031031e18142e780c31aa5063e01e89f5007a059453186050062022c0c786530b9e38047558ead0a0e395201ec031126e00f410d817305c1086e018821b14090bf6120826c843700f410d82e1806227cc03689dc843700c410d808f0c0a0f242e782e109821582170c6050b96280c23e8ea6843712b401e8031043614d216bc871204a06fc2d8421b806227b410d86050ade295c136824d04320a9c1b9817d0a523fc4501426d8ade176c302863b0742244a10dc43f08920d3c8128d571aaa14a426a849d120e1f8c19885db1f2220541c1886f0d22))))) (q (q (q (ReplayFast.packedGroup 6 0x442024c03d025200542ed83c90c0a01241b08641048217447a28f431e82389c22481e0807b00f455e407b8b0a06aa01ec07b007a00542e885cd012202a62e185c5121902462ed806d1e9a06c41b0407b8792176c01e80150c0a0d844e840499292176c07a802505ee09b42b7834903d500f6400801b802a179c1e38605022100560b9803d002a006c01f85ff0092287200dc173007a398400a8267004a006c6f98c8f1cb60f14496403d82e600f44f9803d02e6351a01ec01502e600fc2ff803d0796178436e8091002a05cc01f85ff04b608b455f803d04e61784024807b025a240c0128227068a03b4021820503ce203c18f89a90285024600a8173007e17fc12d803d0bc204b43bf80250662090c6fa809101a639e2048ca0d0f8900f600a8173007e17fc01e80d5012204b400485cf00da0a5a048c01502e600fc2ff825b007a035409680250036089c274833107ee01b474980911bf100f600a8173007e17f41e480d5025a096c012801b0efe0cc401e8dfb192e0fdc062809189ba1adc3ff403d807e04b400d8025142608b455f85fd079202a4645803d09aa21bc3e880690fce335c24e8529012102a601f825b0efe0cc4096801b1426168c2fe85e109ae0a2410b83450436108c4a8828504aa02a434d82d9087e17e414c83f307b21e9210bcc9f042e24b206ac17304e60054738803f00da39bc0968025003637d464884d7007e17f41e48e7b0bc2096c2d18a130efe0cc41a282891cf20364126821b1cee33944a88255050e03541228e73029e1bbc45d428987d21ce2139c01502e60f8c01f414380da325474a8df91d1a368474881430dde0adc4734267802a05cc096803e815317fc2d1824d142602a4211823e82e705cc54f424d8bc217fc12d85a310fe089c1a2821b85de22f4021417382e62c52103c5d31add06ee0358cc882e701b439681730ca2086c50c418f8d76194433e8371135105ce57c806d0e5a00540b98a190ba604b401285ff00121e0c144825b044e0d1419885e111d2165c14c82d903ce08141d04173802a1cb40b98a19079218143c1860514062cac15d84d508fa112424a82fd15ad05ce3278a190c0205cc13785e5159104be7bd852d1edd013e2e885cd198500a66b687391ae9005600a8b05002a00a4027812d0102143a027c24d002a063c00a812f006e013a097c08103763542096c5ff04b622143918a130702089a093c651025e2312078c41f01ae371a00ac01513c50246438809102f103b61dc830904a9005600a85990ba603b400a8b2881db093400a85d31611005658a80151001019626c8924802b019400a85d3005e01a41268d0880cb00bc16083b7040e186420186d3025a049c032864b134a03b200ac0f1002a174c01b8069049a343200ac5d300d2099c2f3802906da0934302802918f2334c00a82b3114209cc079814b19b109ce014802f078e31e468883030c36036466c8d0f099212dc44e42679a2609361e0824d04ae179c01484730c0a00dc547843100860ffc291820514b5098e2e58f4884b3020464d42539ac2035c6af40f181e215c4078860304e503c6078825307c60592129c3bd0453020437341ad8102369a078c12913c6180c33383c7162606b402b40e38b9633f201cc05901f625e40108259158201641e5801515a9008602c80fb00b2096403880390816176c129807b004101261e58651206100e60388038804300841e5800d04b21d8c401802f009203c42d680e2807300e42908a1880730164017803902c907e60408ea0824714dc03b812283af02047474059895201620bdc5d1148905be0798e2682cb020474141298d9e1cb202cc05903ae01c402c803115f2016602c80f90252179c083802104b21d8c1d7805901ae05ec13181651dca01ac67e897100860a2c4aa816f06b1059606b82670386179c083825914321d9c19d897102ca01ac669417b8252179c02c826701e60ebc010828d0622170412c876310060c5c18482a7106625c41a281a308a226cc0c685ef02f61574305867d0e59070e0408e74825304a402c80d7038607e4101c9e31cd907e60388059007e07e410180711655080e038803f01ae283c0798ac683f301c450c803e8387016406b807482cb0acc12c8227044216ec1148803075e0b640f7894b1f66070a094c1650a4100c60188e7e81e304a40cf80f083db174c01f41e991aa0bca04ac55f012904a601081ed114e0e54078c02101a203244cd81e880b3012c02c888901e204a412c83c100c21d9c4b880148253008412c85e70ec610e40948309068a038a078c04b00b209641e085e704060cec0fc4059853e016444983330c0a03c214fc521053d03c62f283af04b201c4010876704a6081c26f8971150e03c42a440598a4209640388058853f096403880211016067c46a80c9090a11942cf85810b0e015407289fe827f0394007815c817f0394007805c80b3094c2ed8021209e1d8c03d8059054e16b446a82f3017d01660cf813f053e016217dc4dd079e206a129c5db04a5087e10f89e685eb29942fa42e78c9a1cc43b540a181421e9a078c5a911aa03c406642a780421c74068405982fe01640bc42a18b42116c409429f88d215242cf89fe827f16742d384fb027d0206040802f0c22019a147c41103b902064de86110102019c4fb861101020a7c0ea82a7051e) (ReplayFast.packedGroup 6 0x133c1ef80690faa036c6c640eb80f2208204fc01d00f20a3468780f7008b0e8430283c901f6150c0758045013e06fc095842b049a083c2f985f50d8e102207bc089018f01a46b9409f8c0a01142a188fb018e1e02037c5cf00dd02362c9882a80df044c14f801d0c0a0e1c03783270b923cf479f80691ade1e040468089087e38941fc8f3880df18141c3865b0a82201c04f81bf07a606c4226806e816f19e43e3854706a2264431884f48113022400883c904d9007617f801d050603dc03c81d5016e1b5c56882dd05de035c2e58e410aa20f9c28485c305a2086c1b2848a816f004c03c81d504be2b4416e855107ce14242e182d109420d94245898f016e05bc006425f80f23bb200ec07901ee0a0c151801303aa067408984b70b920a941f38509003a0b444fc83650916097c2f8888885470a0c07b801300f207542e48a0b022615441f38509104e170c1688a4906ca122c2f88f988507100c17f40f781ee0bfa12fc2b7094503de201819d00f2075456882dd14920f9c28480f706b20b4207bc3cb01ee086e00f8752833b01e4505411384be0b0203cc0790c060d34141821b058e044c0ce902100060e4c1ad8a4b0f81086e03c865d0c060a0c1a682f9055e0a8c10d835f0c1a124210dc07904360ff2151c2a307f90abe1cd90208547180c1a6865d05060be43169020850708d4261421b869a180c32e88f10996408417c82fd057e0a8a0bac013061d057e65e85cb196104be16386530122000c3e081d30bd2218203cc079058e194c364409187c60b1c329879902260d0419b8043101a1b141b587908117083c0e6407980f20f441a7407987a201e404588f10c0a086c0ba864104620e6402182bf159a0ba4382853d0121022e03c808911e218141e8821b05aa27d40ba808b0c820d240d18231057e0e845668a6f064217ca03cc3d1055e0a0c0af878d1fb20b9412f85cb1382173c097807882bf0bac1ff815f08010d3e104834b043623c41f885c10c8208941cc82bf0a16010a157c3d1055e23c4302821b05aa05d432082310732010c15f8acd063a0ba41908a83069e028424485f2855f0abc201c06b07c110061a583cd159a17040e5822487ff0d2c47686410b8221da175c34b04360d6c47883f10b82089c11282410732077415f82ea87e30d2c1e680a715190f462a885c107a1033e46c88f7019d0fae63c8d1119b2061c68243e5938229421f0c3eb07ca0f821ecc0e5002e09a40d180c8858712dc44f88fe8507197c07e83d905860d2c364821b05aa0f3405382c71362010c118835b11da072408082830266226412485f487d3007c0dc819f0e620582161c2c30a050f9633185cf07d50f8e118820b08290f862e58d2087b3197c1e8c013069623c428483cd131e0d6c1c980428687175484f85f70c8e1022154c343055108461088b3503690c0626c8300879f2074120900b0ffa09c21e2c78503922b3a1e1c02f14690f0627983bf8ca2090c20d421f85ba133c10f43bd81d61fc21dbcf911f021fd446e43a18e9e1d5c1a7439f87961cda1c3c3cb0cae02d21c2c06b1a190e06710806b19b10dee0f0888886e30944126436d99ba01a469e435d85ba3f021adc231039e09fc11041a78202010c0d3819686b308d419d8a3281cf0e7c0bf81770e2a039a1a4c1010499065e31f8051090a065a126c227049a088a1a3c6b102fe1afc23f43398f7617b2193c5c91a150c5e1e389ea862335f40348d168377102c58881ba861f08ec0e7430d8cd20ce2184ce2908be3882181c2dd15a10bf632a8603068e1c4c17cc3c30dd5020e16f833509aa020c258881f12c10bde15287d885e7173c4d342ef8b963dba160c7ad1e5d0a9e15287d91e390a962e7829f8b923c6a14bc5bd0be50a36118820b142d00ee01d82228517110c1ed87dd081d0a26641806918f509ce45f8237041617aa136c08912563e5a133c78d0f56188212ac2510bfe14ac113824d84620d1402141238762048a09fc017027d09162d783f0837303cc0dc42438c9a1daa027c04f14f1022e079808a845b05ec1df421b81f2187a10bcb2b0dcd02fe00b80be80af06f402b408d81e602320d7c64d035d081600782a483c300bc225403980720052010c02100290076205801c80b3016400a41b18aca10f20d5c5fd1fe9006e00d86da830b135406d83848037006c582822900da00dc56d417381023aa2088c43f08e5006e088801b1379030e297803e8037006c00a8734803701b4396801b007e17fc0b981850186397a0c2c03f0baa17fc1e48361164105ce01f85ff02e639bc0c28e9282e7117c501401b803600fa0b2c2d91201050e19d848a8033006445041298cb22432088c02f160a0f9407640f58ea2036c3ea40ed807e03162ff8ff8807b1754121401b8e5a1de456d40158036031400a401b807a00fc0b2801b007a143c040803d807a2c5206ac83512d901fe35d872c807b01b42e985cd1e4a005403f85d30079034e329886881231814320887915064092024c605018500f657c8049007a00540488d6b01a635d406a88e51ae103562bd8d37141e2a146bb40d39ad6034c6b880150d46194c29740d3802a22b45278d76818b096c2ff864081232004024cabd002a01244e18049002a190c17c86590bca25243028ac90c5626e41548327132a0e8445a4049802a01242f085fd0792)) (q (ReplayFast.packedGroup 6 0x3494026802320c6347c3f0875d02ea348c16f837d127a05bc66e4175805e02f43fb898519b9044e03583c2821301ac00285d9003a0f1c03c8061206e02940178c790376344c684804d004614b41c281090006044c68882df06fa24f41c0816f899e13141da4113805e342405e837f19b2133c16e88188213008c0178d090bb20f1c00e81f719b20b741be815906522cdc68840a580f2001400e8113002602ac3c983a700da02941bd8b22814b09cc6af4005800a004c0528109046e05bc446822e82df01e40528b3a8213001400e864d021202ac2eb86bb075605b42a8860307ce05844c7416d872622aa0b0c5d70c9a05a41d641098b720012052c005098e0292075cb35039d02ae0098793047605d40e9820b15e902960758005014a01b411b81b50026007445f820b0e2e02ac0c0850907ce0b2c02181ef055622342dc897302c209040ec878d0972042425889fd1b0612d46ba416183aa1fe407d802b078236242e58d74814b029400240f787ce0b2c13940eb800a01e407580a500da2c8a075c079014a03560368d5e814b0074041c3e705961424139405581ca005c231858c800b001402a82631e2d0156002805500d6155202ac005007701ac6824005803a020c0b680d5000a0af402a8011016a00ec0348a7c80ab01a40608351043a08d42e58cbd1afe3d741fb872f07da38c2002c08302da0354002801d057a172c0348d7f00aa004410889051ec63d7425a833480ab020c15e806901aa172c6bf801d02da001465e83f700aa3d7425a80d707da0fd439381df1c62133c32685d70d76007c0cf82431302249c0d8817e80ab03542e58083197a0af40348d7f000a3d7c7b281d500f200740b6865101f601540ef82df0e02061c71883b7003e067c1f481b91062058429484cf0daa1bb423d400581aa05b4041801d0baa17fc0ea8165014a001400881df05be0ac411a81c703960dc4362816e814b17fc32685dd014a03ac1ac8371035614aa075c5ff0bba19340528573035603da06ac16d0106007406a8b111ad603044c88351043a03ac7918241046a0b24285872f1962388426b82dd16650356041816d03063c9c7968b111ad6035479181851e560b7c26a830107de0a3c1e78e20830b020c0c18b111ad6007435d8211041a020c0b68183162235ac2eb80d51e460074658819d1c4207dc1e285af0b3e0614122419d8bae007426b83ed05ba279c1f984db0332091413381c90f0903560418b111ad605b479681831e4e01e400e81d501aa015479540d581f60f2c0958cb1003a194416f81871c42007c0cf83e90372058429484cf0eda11ec40b86ed01a9015607d83cb02560d5c32883870bae1aec0c783c105ce12fc02a8acf03460e74107893e830b11941404183803a17fc0ea8b111ad615cc11a83710592142c2ea81650d8a083c002816f868617dc2d3851d0e7e1a12045c2c9011505b603c8b3b01070074089816f010612d42e5806b0306347c221806d088223443928ccb1a46337426783a30c9a1aec2eb82d905e205b40758241124e09c20c1c5ff003a07540b280050e12060c69181851a49020e0b78113010601ac6868443037e3444456819d0e8106fe00e86bb037606fc106c5c3000a1b7c3c98348837f175c35d864d1a1a110c2da8d130a5a283c7f78cd9099e03cc00f82431302249c095837703630eec14e419d91e6344a041c06b0bfe00740ce80050b8a06c4688808305960b241b841b1833a1714002801d037615cc13080f7132206ae16486bd10c106762ff801d0e12274c688864f030a344a0b7c11302de01ac00e8d1d1a160f2c32880c51a3e110c0ce842500da103466580c101f63494095858307ee23743e787d1106a1ea43bd81ab1a460b7c070870109a625b4332829483570f041df821f19b90676221801d0ca20f2c0368ccb01f604ac63e83f711ba0a2c3e585291f4a107425883d482df01ac2e58113003a34241e5865113a63434221801d0ca20f2c0dd80c101f6344c095816f0002067468883eb05be03840cf8b1a833b00741ab80fb01820f040c783bf05ce3364267805505ba064c115416f879604ac63c8d13003a3e641f58cd9031e233416e84b113c905962ff879301ee0d641b841398ca2274a089c06b00f2038e0718cfe807700ec1188891039d00ee301803b046a0c3201dc03b03a503de2b9823504a903ae301821d018f08d41a440b5841a1e3a00ec01d07c9006600880188143082400889430706149c51b81d2813f172c6e440898b96334a022c06b19a9007600e86050aa2007402286050112062404f89a11a41027e1f085cb018d0226022801d0c0a06241f085c90b9e0282022c2a700f2007402280b507c2282c0a2845f051a02241d08a4901e603ac179809f00d2271a075c0f31e86027c063408980f200741f08a0b011a022425a80c6816b011425b83e1033a007422f882700f20a3404483a10b92173c5248f3d0be2027c050c0691add027e1e48605016a175c095801f033e1a8448181390692083c2f9408980f20f24302849303aa175405b808d03560d643308371041e1b0484f85f70c8e0fcc0508727087e189426783db0d56402c0b2406f8c0a0d443e3854713220f4c16b825d08e901160378113003a01e41468045003a18141c3809f07c2022407582f70c0a03ec2a188fb0f0206fc21f843d09fe) (q (ReplayFast.packedGroup 6 0x9aa0b0c9910c8239aa0afc15f00b217843af4025804a1c3c132804305da178413281fb03d5057e00a81e30041056618d8934829709c4304871e827b267409e4145824a284c12d8557044d04f60fe871b14e6079c53681d0824b0054199804b0041048676880d71d7904460408e5280ef01dc2bb407180e20052084c4c90a021fa4515886c80fb07fc02c405581ca005c0cf819500aa2304229820500f903ae48e8d5a81c7001416e801b165a0a52063c4d1087501160228131016b001401f8a590035011605a80c7000a04c40fc81310c0617243338044818f04c40028067016b0014098801b0d96184402680c70b9602d2063c01b1d02013475040b78ba6006a05ac0051cda04c479040ab8cf2151c3e3835113220874541892080bf16bc240805e80731dbc0de803881433b0c83185c90fc23afc3ae80bd129a381a04fc06b19f1023e67b80691ab101e643f8573059e08e4579406f8c9218da029c081118d011600281728083081402a8548804f0da404940198e5a00160028a930031007655a8de28033006400e8027000a335403482cd1a59009e2e58005003a0b3400c8cd300d234aa00ec0190142001400e8605004e01046ec8ded08be0ef46f04027803201e41d280268083172c013c0190142001403c8605003a36e46e38dd308be0ef46e54019800a181400c801d0cce023c00c800500a6011430280a1006e00bc166806f0b9602d416f80db056201a440f82311b16360403283a10e020db42ec8693004e2734359804080df001400c8045059a172c037408f80320014302801d0cce014c00c802f0142001401b80450c0a0b342e58d251a46347468f8ccb01b60c0412385d906da201416d8027022101160028605003200743338045000a18140508019006e00bc029808f059a031c16f80db056201a440f82311aee35b403287010e8a34dc34989cd0d66071c4bd408f8c0a00dc03481891ae101be0028019006e07d2022c0050c0a006400e866700a600640508005006e18140228d111a1a344c16f83010e02336401385d9031211cc664843f0c39011600c802f1a1100660028019005302dc037401980a600a400e80050c0a0ef404f804500d2172c7a88d7b011e035c71780190115027e02280290aa90116014805301423c7c16f8d05000a181400e81d5056201a411882351ad20d2402282c90d8a083c1d0829710c100a6014809f015600740028053014218140ea80e308be0b7c06d82b100d2207c11a80450b963db46c08f7306920dcc164850b1c7217c404540e38052027c055801d000a014c05086050b963dc40a280d71c86006404580b580d23622014c09f0156007400280530142181405a80e308be0b7c06d8f371e620ac4034881f046a00a41b983491c462464164850b0115038e002860500a6102c00e8f35028a0c2456c80190116031e0348d748117067c48181970afa0d2410c808a816b0284002801d03aa0112055c00500a6028404f80ab0b96347422f8d22808b011406340ab9a12117c68840a1800a18141e480d90039014e002807900a60b3407180a100f2172c0348d6280a7007402980050c9e18141e480d904dd014e03c89fb000a18141e4801d01b201e4029809f01c602840ea8359018e0b5c055872b002202d4104861300860934447806904a5031e2ea860502ca0d641b8801105921b14107808b068617dc09e87cc814301e40348d5e80a701e44fd8079000a18141e4801d01b2027c02980ab0022028405a80c68157172c7898cad1e0e02961fb837880a701e400286050792007406c809f008a3b9c7758eef1de2014c26a881d0eda0b641718e13123e007c0cf83a3025628b415087bc813f00741c880048113040406840458c0a1dd422e82cf04c216ac4854005800a011404f8ddc808b001403c80a5008a004c0448dcd01560dec0368d2c8157373400e8dd90aa208dc2dc88bf0b7606d46f481ef022632242218ded11ba3ff43794089808a029400285cb003a004c2a882370b76044c4468dd2808b0014022800500d60222052c00500f21ee46e04005815601e40528b3b05be2b4400280eb098a02ac03c80a5005e01842ec801d078e40dc59d82df02120af409085cb1ebe3d747b28069096a35fc4ff84cf0d721db2090c0a500f2001403080ab003a0f1c2ec9037167603ac0138109057a131416f8f2d1e4e01a46b589ff033e133c14782411486048406881250525042600280a5009a0af40348aba81d701e400280a5005e02ac03085d9003a0f1c81b8b3b01d604240af85cb1c623d7c7ae814b1ec904267918f2d1e4e0c041c040eb81561a1c03c81d50616029400280610bb2007459d82df009a17fc07582b106b20dc40e581c70d8a0cbc26685f681d701e40028061014a02ac00e802f111a08d4026831104aa0a243c781ef10c6336c0348d3a81570294002802f078e0074084822f0c9a178c38480ab000202f43fb81c90396188c3a3822105360eb2055c005014a00740558109045e001405283c7003a1c2405e88cd01d607140ac82dd13ad04263278317045d02ae05280791675029600285d9003a0294084801301561e4c1d383ab046e01b44468303022619cc2f58d40822716e41f384c7132e02ac1d586bb02c205b44c74109814a00142ec807900c20f1c00e903700da01ac08481e1067e044c25a85cb1996) (ReplayFast.packedGroup 6 0x35c75840b1894a17ca054ce131dd63b9c7728a0f1de1026e4af80978b9e29aa04ac5c912bd024e2e7895e80ff03ec29d81a502fd003e007874a80fb01b4057407b8bfe1912039c00f00e5017e0be807b02ed003e2e18551001d01763528eb8804f172c763400f80120f2c03e805f00120f2c03e817500ba0ee4013800901520f2c03e85c5078e003c2b982cf032a01fc0498861021101762e1805d012a21fc128898b0085025600483cb00fa017e3b7811080bb0f2c03e809b0285009e00483cb00fa05d40048027030e01fc02e809300be085405f405f879601f41e381570dea042202ec02702a20172013c5c3004e04d419e405d801202a41e5807d078e02fc02e8891067a0bc404a80558ede011e01f8e4a801f02c4130802700be054402e4009808e003c004809700aa017e07285c50b7e02c401382f102a21b0402f882d0d5102c6072871e8137170c1d88027085501560048047001e002c2578054812f04c40048047001e002c1e384af00aa019a04ac0bf02e217142df87110bde1aa2004c04701ca003c05483cb00fa01740a88153012a067c1e5800900160f1c065868d0b0e13ea02ec0e5079601f4004800b017e05c402f86f70276017404ac183060d017e00481a9026e032a02ec0090016054418e813a808f006c1e4804185a62862007c3cb00fa00242e285bf001e01041d483b900be024c0b986c1008e026c18d831f063a025402e80e9012e1a9c07780e7016202e2077c8570b4e0f2c42b88830a9606342b384bb1096214443680ff1091039e00585c30446248c0bc40b18c4e09aa04bc0090082003c054805f0126026c18f831d00c60fcc02e80e90d820c6c16c83c702e60ec41e585c30b7e133c464848f0a2e025c05885f281370f1c36083cb001217142df809a808f003c020805f0d820f2c00485c5078e16fc023809b8d5a1624464859102ae255a023c00f0082002418f831d00c6101c02f8041001e1b04004831f063a018c1f9805d05b2011c1e583c70b8616fc2f9809b099e13f4058c9cf04822acc210409b80820c7c02f80930d82025418d82d9008e02a404d801b07960f243c282b9015a135c545806d05663bea04ac5c50b7e1b82023c00f0082017c360809302e60ec405480090b8a16fc04a831b063e0c7402e806301d2101c04b86b5001e02a40498095063e002418e805d01d2018c18d86c107620f2c1e380970f0a011c04dc853109a043c4234097878e0f2c0a788c90d3e0f2c1e388cb0f0a092c023885910aa216c30b86cd1eb1025636083cb0b8a0f1c2df827707720ea41e580090b8a0f1c2df86ad0b12232427e851b0a2a123c2828323008e213c426810d108d024e1e585c5078e16fc03f819d0d5a162427e80b115b901fe195832d017d017e05483cb00fa0f1c280830b00be025c02f83cb00fa02a418589d907960f1c28080e680bf28941e5807d01520c2c1e3850100be03bc77c8e8705ba025442e405f87962aa2020c0a9079601f41e3807f0a020c2c02f80930136289455480a907960f1c1e480fd1df23d6c7a782dd0a5a217c020802703d23eb207ec0a901df135c42e82dd1451026e05483cb00fe01f418583c70a02025c04d80e781ce2a746fb40e789aa217416f8aa081370f2c4ec409787960f1c171885d09ba1364556409381520f2c03f805f00fa0c2c1e385010036024c42e83c70792025404b809b09aa38ac0368d3881370f2c0778e22812f0f2c1e383c909ba13647a3806d1af102561e58a1f149a0f1c26b89e081270f2404a82df012502561e583c7079202541718769154e385c70a8aed1c3902561e48d6700da3c0a049c6e905ba01b46a0405f82e603940988009078e017c0d180c904d2019a02fc17301ca002402f80270199017e0b980e50012003c02f81730126002c1e483b31472048c21a409382e604c404980fd0085024e1e383c9001e0534049856d031604fc03383d900861c1c229843480ff02a41e5807d001217141e385bf012e01fc00d80e51f5a03240d183050b1626441e5807d01520c14072800b001e025404d407f812e02a41e5807d0012002c2e283c70b7e003c098807f01ca3eb406481a3060a02542c5809b835611e443f804280ff04c405483cb00fa002c2e283c90b7e026c1828a77072e0e2c1ca818d02fe15242bf807f0d4d026e0988097079617141e385c30b7e003c13b80e7013604d4021409582ba063404a415d879617141e485bf02b9026e1e5800b0b8a0f242df818b02ee05e41b3809b0abe05762a488570afe1ac2073c3cb0b8a0f1c2df82770262025c00583c9068a039a04bc3cb00fa00242e1800f004e050c128816d044a025c0b7815c82db0f2c00585c5078e16fc13e821900860e4c1cc839b02d9009e2e1800f020208e4013822482db0d1c0b641ab8316286c049419d863e0c7405f419581ca00241b28187146e0e3c0214187864a0c8c05f418380120e4c1ca80c882eb1dbc00d40fd850a04fa060c39302e901f62df807c817735dc6b88d6b115a35d202dc0c1005e0f2c07e865f00b6175c05d89c70d76274c315818f077e127c099887880b7271c0c1805b088d060e0c180eb000a111a0c1c02f002a26740c185db04020bd40c38363049229d20c3c73d0a3e0c620c2c65f0d91060e3cf8014830305a40e6417581f20aa20b9c0050262006a0b7c38d04fe)))) (q (q (ReplayFast.packedGroup 6 0x33da013c09b0ca6027c04d865300160f5c2978054803b001c02e400b803a009c00580650035002e01380110ba6002a00ec027037a0072013c0271d69001e00383cb0272026a003c02f00aa020c04b895f002202bc0038011006602ba041c09712be00bc00880af0ba6172c023806d01d601ac0418cf8813f0b1c36440298a86027c3964011802200a43028543013e026a001c00314ed017e001805e814b000c2be40a180060efa04fc003024d0276001818e812b000c0d7409380061bf2048c0031205023e001889880e7000c039408b800605da006c003001901a60018178806b000c0be401180220174014c605017e0492008c029002100ae0fe85db016100a624980bf00b100460148095002217347598029012a1744024895e8053000c01488a90056173c4af812f01a500ae001802911520242014c959002302740de801d0022009c0088035005200aa01ac09d0c0a154400183c9013a04ac01a402b80561d6c049402b813a18142a880eb12fa01a404740298006181404e8551079204ac015808b0051023e66780a518ed00ae4af85cf002100a61e4809d011a18142a883d7002226ec2e7895f01b2172c76b8edb005211f43374011800602740de86050792007475a8011001a025c4af85510aa608d411880d90f263b0402187390b2e023c7038a890ffe0a5419882ab0efe184c12e802a811f007c0474011813a0a4400080130022328c6d7809f12be0adc1618e07051a023c0018605033e052c481857d034e086410781590399027e001809d00260f5c30283c901b23b04047808d0052022c75e866f08fa381a04ec0950ba61d9404ac01b011a044203ec5ff06e100260028008804b00940af400f8006003a010c0210321018e001888880670f9c165850904e61fca00ec01d0066018c032c04d0221018e16680af0006008c1e387530b96027a019c033006b03ac03481088067006c0758a9300f90076005801d15262b1200ec5d9020e023a005c003015e09d403680eb1112004c3b780f2800f01ac67b400381ca007406580ef000e0f5c001801d01ca011c04e80cb09ae02e406b8493021603e475d800b0b76175c2a8830b151214040198eb7086e1f6c5004033813a042c00380cb0926035c072801d1d82000c09080b908fa02ac761400b803a039406580d7000e000c04e8493024202e4005803315721814434809712be193c08e8ec308fa3b02019c0e50196035c0018007013a007424981210016110c50788d11d8640dc3f44007803a039406580d7092603e475a85d900c6001c0308eb7049e328c04a80331c923aec0358cf707ce044c6d782ab0fd20282019c01d01ca1dba003c0cb01ae039400e80071d823ad42ec800b0c0a047401a4007803a032c06b80e500c63b0c75a85d90926000c09080b9013a001c26c80650066205c19886d108e6268c3bf4095813a007407280cb0172035c7608a8900ae1364420849d0fc61fac81e88150b2e279c08c8695052a0c4c0a4866d062a0d4c82c882280c7007406580d701ca3ad42ec80b9013a002c6d78063012a2a24378903712bd0256072801d0196035c4ae8eb480c7039400e80cb01ae027426c895d1d81000e072800300c60594072801d0135018e06580d701ca00745624035812a3aea00ec0ad003a02b400280cb01ae367405680350172032c24980f10172018c04e82dd01961744098878b0f520a54155877b015a035c24980071baa374403287f71ba5018e05680350172027416e80050196035c24980f903b63674078801d03e217644978c871a56041c030401d806a02e406580d7092603c400e80371b9201b40268d2a806b02e404e82dd000a032c06b80e303ba076c01a87ab052a07046ce403583de090404e80cb09ae02e416e80d7000e000c80584db07ba234c38c811907e610fc0c980b3028200d406880631901038e04e80cb09ae02e416e80d70f1a1e2c80584db1fb21ea41ee88d3022a1c64319849d052a143423885750a9a19dc07440ad8172027416e80cb021a135c056878d1f022b9a056c005021a02b404e80cb0172209c06b8e770102006c16e84d70af20f7c21f83ed07e603e4249810b01c60f5c072800703ba076c12081ef01a206640b1830b0a0203fc0828928815b02e4065809d07da0b7426b857907be11c4071850d015a035c4a5810f0f4a1eac1fd903d1f023f643eb871903ba127455585750335043605c809d05ba001406580d701f204344a587a5102a043c2e885cd0236048c0308cb28247173409880cb01ae3cfc01b85cd0172032c06b809d16563cec65980650c1e3cf208dc00513c60432087c0b9013a0b74540410d8196035c0798e6c81c702e404e82dd0196001c26b863311a21f8c3f5843f207a3e042cb811b03ba24e407140fb887e01ba05cc0f90196035c56180cb01ca001407c80b8819703ec06541098b9633e2065caf9137a032c002805c81ff027416e8295042e280c3d285d509ba204207ec01b009a075a079c01b009a070a077c0d70ec903a65ab9040813b03cc04e40e7800a080a03bc7030c0601da04ec0070006027400280e70cf6381a073c09d000e000c33d809d000a26ea04ec09d0b96174c6fe40e581f6032e55b805881233aec2e680971c9202444af40bf8e0618141008145074202fc2538181070502fe2ed82010be6155c25285768173) (ReplayFast.packedGroup 6 0x1400d8073059e0d142b9836704c217fc2ea806f0052118c13d823f04261cb2017c001000a0e22013c5d30002009c00f80050036013402940278ba6000c0138001000a24da013c3f7005a009c48485d30006172c0008005007e006c0468a590e5a00346fe40278ba6000400283f7005e009c25984b5005a00c46d480030002001401f801b011a00346c740318002001401f85ff0036098426b88cf018e402c4988160805f0004002803f003602342174027816a000200fc01f005e000200fc0e70001005e0008003002e0014552801f0006008600281b6803f000c00285d3192e00c403985d50ae617fc167826106ce01bc014846311bd005e002801d003e056c00f8021000a009c01980171cb604c477840178d96047c456843f19523bac00b85d50bfe09840b3863c8067293c002834b059e00fc15d88ad06960b3c65a80730709009e073801f800a009c039801f00e60014019834b059e07b2019c0050ba6323a013c01d00420014013802f03da15cc2ff82cf04c20d2c19d8a590baa174c73580fb023d00be00285b2804f001401385d31cf9009e00285d31cbe009603d803e804300740108073004a3cac0358d10804b009400285d308d5009600280a2804300144e48c9e803f174c649401d811a004a001c003003e007404c805a803f00942e6801f003a081c012401f804a174c001802f004217fc00380250002007c013802b148217342a2800f1965007e035801e804f00940b5800f0a8900861e5800b02720052001c00315ae0092001c001000a1cb400e801f00d6008400180250ba6173401780271a1500be54f8024804f08cc02d40218002009416e80030cae0f2c8118007144607bc0f883cb0cae408c01285cd0ba600040028cb3004e1cb200ec06d003d000e012801f000201b400185ff004200bc2de8651003a05ec26e89c704c20b3c19886d901ea1be446d402f818a000e0008005003e102c036810b03aa00bc019865f00b606141e6834b05aa19c403f83ab0182000c4b98087010a01cc06781f3020500ce00f8025000200740198a2702620b8c26e85d31de203847754033803a007c012802b09ba000416e8131000a0aec0708216805700040028a02803b007401240298baa192431a40278002009409880a1013a066427684e1080900960128651000200140768026804b009400080050036009c01f82cf066217fc1cf802905ba0d74498829903de402c3d28815045a175417d4029805200040028896805300040138005007e17fc00d8261085615cc1e581f7033e06cc0284025800200140128e5b00020014013803f0bfe00f2013c02f0002001411e402580020014017806700430f2c32f89d2803f007c1c8800a803f2864000800515b5007601789e2802b00540008005042d005600e8001002a04c40098007000a00942e9801f1dc63c5c79082b313a2009c78f837d05be290449e83551c3e32bc2678d6900e60082013c001000a175c35d864d004e0b6414a87ab1fb2418c258878706361a0200fc0150026174c2e6801f1e49009e2c486a913560b8200fc015004a000400e85d3004e04c40f2802915ae003c00f82ba805300540358544803f0004221852d1fde133c036802703ca2b5c00f8b14804f0004098849300263b9477880a9088601b42968d5f00d63fbc67e84cf00e6007a012c025153e0052012c001002a04c415d8013002a286457c8015000e00042e9801d004a0e1c78f8a4106aa32bc6b48073007500961c38001002a007401287d501b62a5a012c0011efe133c00384430ba601b403580250052009c007801f190229046ba40279a6e01cc01340298ee22a5a00fc013003e067c4ff8a15012216bc2cf815508ca0222013ce2914823232012c001000a3324688802107f2336200ec013002a2a7c1e38001000a126402b8a18802b000400282288027004400986050792001c0008015003a00942e885cd03123d4c77a80d9152900963028001000a0624033401d802a18141e480070002001400d84991406290454f4015802618140038001000a005400080050036174c2e68605079212645018cb3162a2a7c4f180930039005610b801501010076000800500360acc2e682df03ea26dc4e540158312278a009c001000a18140148001000a18141e4849900220004002803f0c0a2be45018497153d0046000800500921cb2005c0190001001e0008005167206b2000c0070002002c02c8015005e012c01c80668017001c00580770002001c008821c8017001c38180010bb6080445f800b046a155c008804304ae079c1ca80a4802300ac25287b306c5002e00385db04020ebc38180010022073400584a70d5e181c0b4831b044a010c2e0883f06de022c02f8035034204cc4b182f5105e16a42d7808f0a91002e12b89728003001c2f0812d0b4601c412d8025000204f403e4007802202bc009800700d601b401980ea800f004405787f30026009c00e809b0cc6002c1eb8007002202bc3b78e47008e17fc2ea8a59059e0984337800d066214b46f884d7108211dc7e88e5713261bfc16c86b10d522acc28c84fc801b007c0cf85ff059e09842b98091068a065c38f827110fe248c0d98463008601a4006860b0a9217142ae80de806701cc06e4013802202bc0358055002600ca02ac011015e01ac03680eb01361e4c07b80338212)) (q (ReplayFast.packedGroup 5 0x173456b8cb305ba07c451180068007000c0088001002e04c40cf800b000a036400a80910ae600341098009047d006e0058a9f002f000c00080050036004400580271ce2396c0e180f3003a29642b982cf04c2007c7378e7b06620cec1a2852d106e37d438f8271050e10fc277804280230044009c003004e00840004011804e002c0008005002200ac561801d004e000400280170bfe004c0e1401780020b7c005801501b6175402682610faa207c00f84d50df5004e00081310bfe286459582bb00ae22b400f4011802200ac0008173000a006c00580270026007c0188061002e015c08b4013800205cc002801b004e004c01180251aee14b46b54025804e0004219806d1622388400780168047002c0138b291abd004e00080050036002c00940118002001400d800b002200c400f802b0027117c54f4011804e004400f8013055a3caa009c001000a006c013800b09aa3fc424e87eb0b2e004c77283751b91004e00080050036111458a40118002001400d800b00c2004400980178016009c0008ee51b92290465840138002001400d80270016015c06a40118016009c77780571e55002e00080050022002c026801b0bfe17541e380270ba217341b08f3a8017004c0058011002e194c01180630002293c00281d506961b241e680a7058a040447681b3019a290c064867f0f6d005e00b8001000a286400d4017800200143d040118016194c2978011004a005c00f8a4f004e00a40168d771ad635c4507842d1a6d00b600f80250002001400b801b001600a43298001079a10b416c8b2715ad00a600880250002001400b801b003e293c01388010175009600180170002001457c801a802f007c00b801d000200143968001000a194c01780c2802f00740018001004e00140db80170002007c002803500520094001802d0002007c527800503e22a5c3968a19067222b456b800d165500d60138001000a00d40e18ce51ce601e404a8760806b0004002854504661cb2014c001149e009c0028074802f0a4400b8029003a01cc32c8001004e001429781c300671514017c06b143100a614880170052009c00e8cb100d631e2014c001000a08cc0274027804e00a4019802f00020a4400285d3003600d400b8001000a00d400f803f0bfe04a201ac001000a006c039804d01fa020421440338002001400e80b6806300dc009402f800200142e988868053009c0148001000a174c00d803f003e051c0008005004e174c12c8029805e174c0148001000a006c04689dc8053000c0008005126e000c0008005008a006c1678331009a007c04680291942173c2968c9d106e003464540298002) (q (ReplayFast.packedGroup 2 0x9e2001c0030bfe001c00185ff0022175c32688690d760004002801f0036005c09880270012002c2e68b2b0576286465984430a5a07c47f785fb1445002e00b80110bae1934434800f0065000e00885d70c9a21a400b800900060102004cad7002d001600883c70c9a006c00080170262009c05e89d3056a) (ReplayFast.packedGroup 0 0x26000400c801b00020044002801f0bae1aec00182dd09ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33850 : (runProg 6 (evenMask 217) (s33850,get4 s33850 0) p33850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h77 h85 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s33850 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1019 116),Z5674,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1853,(R Z6534 u98 98),Z1853,Z1853⟩,⟨(R u113 Z2724 113),Z7317,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z285,Z4767,Z285,Z285⟩,⟨(R u96 Z1235 96),Z5831,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),(R Z6738 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u114 114),(R Z7534 u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z472,Z5046,Z472,Z472⟩,⟨Z1405,Z6076,Z1405,Z1405⟩,⟨Z2239,Z6988,Z2239,Z2239⟩,⟨Z3222,Z7709,Z3222,Z3222⟩⟩,⟨⟨Z671,Z5389,Z671,Z671⟩,⟨(R u32 Z1577 32),Z6260,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),(R Z7153 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5697,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1925,Z6572,Z1925,Z1925⟩,⟨Z2816,(R Z7354 u98 98),Z2816,Z2816⟩⟩,⟨⟨(R u5 Z302 5),Z4842,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R Z1301 u81 81),Z5865,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2112,Z6805,Z2112,Z2112⟩,⟨Z3041,(R Z7557 u118 118),Z3041,Z3041⟩⟩,⟨⟨Z542,Z5123,Z542,Z542⟩,⟨(R u96 Z1446 96),Z6126,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R Z7028 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,(R Z7740 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u77 Z763 77),Z5502,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u32 Z1629 32),(R Z6364 u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2474 112),(R Z7207 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3536⟩⟩,⟨⟨⟨Z174,Z3878,Z174,Z174⟩,⟨Z1148,Z5731,Z1148,Z1148⟩,⟨Z1978,Z6622,Z1978,Z1978⟩,⟨(R Z2862 u52 52),(R Z7389 u118 118),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z343,Z4901,Z343,Z343⟩,⟨Z1337,Z5968,Z1337,Z1337⟩,⟨Z2168,(R Z6864 u118 118),Z2168,Z2168⟩,⟨(R u116 Z3087 116),(R Z7595 u98 98),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z565,Z5194,Z565,Z565⟩,⟨(R u85 Z1503 85),Z6162,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2338,Z7066,Z2338,Z2338⟩,⟨Z3335,(R Z7763 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u50 Z898 50),Z5565,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1656 96),(R Z6410 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2515 113),(R (R Z7243 u74 74) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩⟩,⟨⟨⟨Z190,Z4512,Z190,Z190⟩,⟨(R u85 Z1190 85),Z5807,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2022,(R Z6682 u118 118),Z2022,Z2022⟩,⟨Z2942,Z7515,Z2942,Z2942⟩⟩,⟨⟨Z378,Z4982,Z378,Z378⟩,⟨Z1376,Z6026,Z1376,Z1376⟩,⟨Z2218,Z6946,Z2218,Z2218⟩,⟨Z3152,Z7632,Z3152,Z3152⟩⟩,⟨⟨(R Z617 u74 74),Z5283,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),(R Z6208 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),Z7121,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3420,(R Z7809 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z968,Z5623,Z968,Z968⟩,⟨Z1796,(R Z6496 u98 98),Z1796,Z1796⟩,⟨(R u113 Z2614 113),(R (R Z7273 u74 74) u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,Z5679,Z1027,Z1027⟩,⟨(R Z1866 u98 98),(R Z6544 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2748,Z7323,Z2748,Z2748⟩⟩,⟨⟨Z289,Z4776,Z289,Z289⟩,⟨(R u96 Z1242 96),Z5837,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,Z7538,Z3005,Z3005⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5061,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1409,Z6090,Z1409,Z1409⟩,⟨(R u48 Z2248 48),(R Z6994 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3226,Z7714,Z3226,Z3226⟩⟩,⟨⟨Z697,Z5434,Z697,Z697⟩,⟨(R u32 Z1582 32),Z6268,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2433 112),(R Z7165 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5702,Z1095,Z1095⟩,⟨Z1931,(R Z6584 u118 118),Z1931,Z1931⟩,⟨Z2823,(R Z7360 u98 98),Z2823,Z2823⟩⟩,⟨⟨Z309,Z4849,Z309,Z309⟩,⟨(R Z1306 u81 81),Z5872,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2131,(R Z6829 u98 98),Z2131,Z2131⟩,⟨Z3047,Z7561,Z3047,Z3047⟩⟩,⟨⟨Z550,Z5132,Z550,Z550⟩,⟨(R u96 Z1456 96),Z6134,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,(R Z7042 u74 74),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7745 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z768,Z5513,Z768,Z768⟩,⟨(R u96 Z1644 96),Z6376,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2478 112),(R Z7212 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3559⟩⟩,⟨⟨⟨Z178,Z4096,Z178,Z178⟩,⟨Z1168,Z5749,Z1168,Z1168⟩,⟨Z1996,(R Z6634 u118 118),Z1996,Z1996⟩,⟨(R u116 Z2873 116),(R Z7491 u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R Z347 u69 69),Z4915,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1348,(R Z5990 u98 98),Z1348,Z1348⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6891 u98 98),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3101,Z7602,Z3101,Z3101⟩⟩,⟨⟨Z574,Z5228,Z574,Z574⟩,⟨(R u77 Z1508 77),(R Z6172 u74 74),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2342,Z7086,Z2342,Z2342⟩,⟨Z3351,(R Z7771 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z923,Z5584,Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6418,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7249 u74 74) u98 98),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3641⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4644,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1194,Z5813,Z1194,Z1194⟩,⟨Z2026,Z6692,Z2026,Z2026⟩,⟨Z2959,Z7520,Z2959,Z2959⟩⟩,⟨⟨Z392,Z4992,Z392,Z392⟩,⟨Z1389,(R Z6036 u74 74),Z1389,Z1389⟩,⟨Z2225,Z6951,Z2225,Z2225⟩,⟨Z3156,(R (R Z7692 u98 98) u118 118),Z3156,Z3156⟩⟩,⟨⟨(R u77 Z650 77),Z5291,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1548 96),(R Z6224 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),(R Z7128 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3430,Z7815,Z3430,Z3430⟩⟩,⟨⟨(R Z985 u81 81),Z5634,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1812,Z6504,Z1812,Z1812⟩,⟨(R u116 Z2663 116),(R (R Z7283 u74 74) u118 118),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1031 116),Z5684,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1899,(R Z6556 u98 98),Z1899,Z1899⟩,⟨Z2787,Z7330,Z2787,Z2787⟩⟩,⟨⟨Z293,Z4812,Z293,Z293⟩,⟨Z1254,Z5852,Z1254,Z1254⟩,⟨(R u112 Z2076 112),(R Z6796 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7543,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z522,Z5093,Z522,Z522⟩,⟨(R u32 Z1420 32),(R Z6102 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),(R Z6999 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3248,(R Z7724 u118 118),Z3248,Z3248⟩⟩,⟨⟨(R Z723 u74 74),Z5475,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),Z6282,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2437 112),(R (R Z7178 u74 74) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3509⟩⟩,⟨⟨⟨Z159,Z3867,Z159,Z159⟩,⟨(R u85 Z1122 85),Z5706,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1954,Z6594,Z1954,Z1954⟩,⟨Z2833,(R Z7372 u118 118),Z2833,Z2833⟩⟩,⟨⟨(R u5 Z316 5),Z4870,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1313,Z5946,Z1313,Z1313⟩,⟨Z2136,(R Z6840 u98 98),Z2136,Z2136⟩,⟨Z3051,(R Z7578 u98 98),Z3051,Z3051⟩⟩,⟨⟨Z556,Z5158,Z556,Z556⟩,⟨Z1466,Z6142,Z1466,Z1466⟩,⟨Z2326,(R Z7050 u74 74),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7750 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5551,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z6388,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2482 112),(R Z7220 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3566⟩⟩,⟨⟨⟨Z182,Z4444,Z182,Z182⟩,⟨(R u85 Z1178 85),Z5788,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2010,Z6644,Z2010,Z2010⟩,⟨(R u113 Z2927 113),(R Z7496 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z352 u69 69),Z4929,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1356 u74 74),Z6004,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2193,(R Z6906 u74 74),Z2193,Z2193⟩,⟨Z3115,Z7614,Z3115,Z3115⟩⟩,⟨⟨Z599,Z5241,Z599,Z599⟩,⟨(R u85 (R u77 Z1512 77) 85),(R Z6184 u74 74),(R u85 (R u77 Z1512 77) 85),(R u85 (R u77 Z1512 77) 85)⟩,⟨(R u48 Z2351 48),Z7091,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,(R Z7777 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5592,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u50 Z1726 50),(R Z6430 u118 118),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7254 u74 74) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3647⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4696,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1209 32),Z5823,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z6708,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u50 Z2963 50),(R Z7524 u98 98),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z405,Z5014,Z405,Z405⟩,⟨Z1396,Z6048,Z1396,Z1396⟩,⟨Z2230,Z6956,Z2230,Z2230⟩,⟨Z3181,(R Z7696 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u77 Z657 77),Z5309,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1558 96),Z6240,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R Z7133 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,(R Z7825 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z992,Z5648,Z992,Z992⟩,⟨Z1817,(R Z6516 u118 118),Z1817,Z1817⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7307,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1070 85),Z5692,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1920 u69 69),(R Z6564 u98 98),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2807,Z7346,Z2807,Z2807⟩⟩,⟨⟨(R Z297 u69 69),Z4828,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5859,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6801 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3028,Z7548,Z3028,Z3028⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5114,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z6114,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R Z7011 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3259,(R Z7734 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R Z747 u13 13),Z5489,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1606 96),Z6292,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2465 48),(R Z7202 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3515⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3874,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z5724,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1974 u118 118),Z6604,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2837,(R Z7378 u118 118),Z2837,Z2837⟩⟩,⟨⟨Z333,Z4882,Z333,Z333⟩,⟨Z1327,Z5958,Z1327,Z1327⟩,⟨Z2155,(R Z6846 u98 98),Z2155,Z2155⟩,⟨(R Z3078 u52 52),(R Z7590 u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z561,Z5164,Z561,Z561⟩,⟨(R u77 Z1498 77),Z6154,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2332,Z7059,Z2332,Z2332⟩,⟨Z3326,(R (R Z7759 u98 98) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5560,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z6398,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2487 112),(R (R Z7238 u74 74) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3613⟩⟩,⟨⟨⟨Z186,Z4464,Z186,Z186⟩,⟨(R u85 Z1186 85),Z5799,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2016,(R Z6674 u118 118),Z2016,Z2016⟩,⟨(R u113 Z2934 113),Z7500,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z359,Z4957,Z359,Z359⟩,⟨Z1360,Z6018,Z1360,Z1360⟩,⟨Z2205,(R Z6922 u98 98),Z2205,Z2205⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7624 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z5255,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),(R (R Z6196 u74 74) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R Z7097 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,Z7795,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5606,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6442,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z7260 u74 74) u118 118),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3658⟩⟩,⟨⟨⟨Z262,Z4734,Z262,Z262⟩,⟨(R u32 Z1219 32),Z5827,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R Z6721 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2976,(R Z7529 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5027,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1401,(R Z6064 u98 98),Z1401,Z1401⟩,⟨Z2235,(R Z6966 u118 118),Z2235,Z2235⟩,⟨Z3207,Z7703,Z3207,Z3207⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z5353,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1572,Z6252,Z1572,Z1572⟩,⟨(R u48 Z2408 48),Z7138,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,(R Z7846 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R Z1015 u52 52),Z5661,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1843 u52 52),Z6524,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7312,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1022 116),Z5676,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1854 116),(R Z6536 u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7318,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z286,Z4772,Z286,Z286⟩,⟨(R u96 Z1236 96),Z5833,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z6740,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u114 114),Z7535,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z475,Z5049,Z475,Z475⟩,⟨Z1406,(R Z6082 u118 118),Z1406,Z1406⟩,⟨Z2240,Z6991,Z2240,Z2240⟩,⟨Z3223,Z7710,Z3223,Z3223⟩⟩,⟨⟨Z689,Z5392,Z689,Z689⟩,⟨(R u32 Z1578 32),Z6262,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2430 112),Z7156,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5699,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1927,Z6574,Z1927,Z1927⟩,⟨Z2817,(R Z7355 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R u5 Z303 5),Z4843,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R Z1302 u81 81),Z5868,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2113,(R Z6808 u98 98),Z2113,Z2113⟩,⟨Z3043,(R Z7558 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z545,Z5125,Z545,Z545⟩,⟨(R u96 Z1450 96),Z6128,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),(R Z7029 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7741 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z764 77),Z5505,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u32 Z1633 32),Z6366,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2475 112),(R Z7208 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3553⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1155,Z5738,Z1155,Z1155⟩,⟨Z1989,Z6624,Z1989,Z1989⟩,⟨(R Z2865 u52 52),(R Z7390 u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z344,Z4903,Z344,Z344⟩,⟨Z1338,Z5974,Z1338,Z1338⟩,⟨(R Z2183 u98 98),(R Z6875 u118 118),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u116 Z3092 116),(R Z7596 u98 98),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z567,Z5196,Z567,Z567⟩,⟨(R u77 Z1504 77),Z6164,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u77 Z2339 77),Z7082,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3337,(R Z7766 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5574,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1657 96),(R Z6412 u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2516 113),(R Z7244 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩,⟨⟨⟨Z191,Z4620,Z191,Z191⟩,⟨Z1191,Z5809,Z1191,Z1191⟩,⟨Z2023,(R Z6684 u118 118),Z2023,Z2023⟩,⟨Z2946,(R Z7517 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z379,Z4984,Z379,Z379⟩,⟨Z1380,Z6028,Z1380,Z1380⟩,⟨Z2219,Z6948,Z2219,Z2219⟩,⟨Z3153,(R Z7688 u98 98),Z3153,Z3153⟩⟩,⟨⟨(R u77 Z645 77),Z5284,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1535 32),(R (R Z6216 u74 74) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),(R Z7123 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3424,(R Z7810 u118 118),Z3424,Z3424⟩⟩,⟨⟨Z979,Z5624,Z979,Z979⟩,⟨Z1798,Z6498,Z1798,Z1798⟩,⟨(R u113 Z2615 113),(R Z7274 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1028 116),Z5681,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1871,(R (R Z6550 u98 98) u118 118),Z1871,Z1871⟩,⟨Z2749,Z7325,Z2749,Z2749⟩⟩,⟨⟨Z290,Z4778,Z290,Z290⟩,⟨(R u96 Z1244 96),Z5843,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6765,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,Z7539,Z3006,Z3006⟩⟩,⟨⟨Z512,Z5063,Z512,Z512⟩,⟨Z1410,Z6094,Z1410,Z1410⟩,⟨(R u48 Z2249 48),(R (R Z6996 u98 98) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3228,Z7715,Z3228,Z3228⟩⟩,⟨⟨(R u77 Z705 77),Z5439,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1599 96),(R Z6274 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),(R Z7166 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3503⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨Z1114,Z5703,Z1114,Z1114⟩,⟨Z1932,Z6588,Z1932,Z1932⟩,⟨Z2827,Z7362,Z2827,Z2827⟩⟩,⟨⟨Z310,Z4859,Z310,Z310⟩,⟨Z1307,Z5874,Z1307,Z1307⟩,⟨Z2133,Z6831,Z2133,Z2133⟩,⟨Z3048,Z7564,Z3048,Z3048⟩⟩,⟨⟨Z551,Z5137,Z551,Z551⟩,⟨(R u96 Z1457 96),Z6136,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2303,(R (R Z7043 u74 74) u98 98),Z2303,Z2303⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7746 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z775,Z5524,Z775,Z775⟩,⟨(R u96 Z1645 96),(R Z6382 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2479 112),(R Z7213 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3560⟩⟩,⟨⟨⟨Z179,Z4164,Z179,Z179⟩,⟨(R Z1172 u21 21),Z5752,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2004,(R Z6636 u118 118),Z2004,Z2004⟩,⟨(R Z2890 u118 118),Z7492,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z348 u69 69),Z4919,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1351,(R Z5992 u98 98),Z1351,Z1351⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6896 u118 118),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3105,Z7603,Z3105,Z3105⟩⟩,⟨⟨Z588,Z5229,Z588,Z588⟩,⟨(R u85 (R u77 Z1509 77) 85),(R Z6178 u74 74),(R u85 (R u77 Z1509 77) 85),(R u85 (R u77 Z1509 77) 85)⟩,⟨Z2348,Z7087,Z2348,Z2348⟩,⟨Z3352,Z7772,Z3352,Z3352⟩⟩,⟨⟨Z926,Z5585,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7250 u74 74) u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3642⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4648,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1199,Z5814,Z1199,Z1199⟩,⟨Z2027,Z6696,Z2027,Z2027⟩,⟨(R u50 Z2960 50),Z7521,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z401,Z4993,Z401,Z401⟩,⟨Z1390,Z6038,Z1390,Z1390⟩,⟨Z2226,Z6952,Z2226,Z2226⟩,⟨Z3157,(R Z7693 u98 98),Z3157,Z3157⟩⟩,⟨⟨(R u77 Z651 77),Z5299,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1549 96),(R Z6228 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2388 112),(R Z7129 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3433,Z7816,Z3433,Z3433⟩⟩,⟨⟨(R Z986 u81 81),Z5636,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1813,Z6506,Z1813,Z1813⟩,⟨(R u116 Z2664 116),(R (R Z7284 u74 74) u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1034 116),Z5685,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1900,(R Z6558 u98 98),Z1900,Z1900⟩,⟨Z2795,(R Z7343 u98 98),Z2795,Z2795⟩⟩,⟨⟨(R Z294 u69 69),Z4819,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1255,Z5855,Z1255,Z1255⟩,⟨Z2083,Z6797,Z2083,Z2083⟩,⟨(R (R Z3021 u51 51) u57 57),Z7544,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z531,Z5101,Z531,Z531⟩,⟨(R u32 Z1425 32),(R Z6104 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),(R Z7000 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,(R Z7725 u118 118),Z3250,Z3250⟩⟩,⟨⟨Z724,Z5476,Z724,Z724⟩,⟨(R u96 Z1603 96),Z6284,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2456 48),(R Z7181 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3510⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨(R u85 Z1124 85),Z5707,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1959,Z6596,Z1959,Z1959⟩,⟨Z2834,Z7373,Z2834,Z2834⟩⟩,⟨⟨Z320,Z4875,Z320,Z320⟩,⟨Z1315,Z5950,Z1315,Z1315⟩,⟨Z2144,(R (R Z6843 u98 98) u118 118),Z2144,Z2144⟩,⟨Z3052,(R Z7583 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z557,Z5159,Z557,Z557⟩,⟨Z1479,Z6144,Z1479,Z1479⟩,⟨(R u77 Z2328 77),Z7054,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3318,(R Z7751 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5554,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z6390,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),(R (R Z7222 u74 74) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3572⟩⟩,⟨⟨⟨Z183,Z4448,Z183,Z183⟩,⟨Z1180,Z5794,Z1180,Z1180⟩,⟨Z2013,Z6646,Z2013,Z2013⟩,⟨(R u113 Z2928 113),Z7497,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,Z4931,Z353,Z353⟩,⟨(R Z1357 u74 74),(R Z6010 u118 118),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2197,(R (R Z6907 u74 74) u98 98),Z2197,Z2197⟩,⟨Z3121,Z7615,Z3121,Z3121⟩⟩,⟨⟨Z600,Z5249,Z600,Z600⟩,⟨(R u32 Z1520 32),(R Z6192 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),Z7092,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,(R Z7788 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5594,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u50 Z1729 50),(R Z6432 u118 118),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7255 u74 74) u98 98),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3649⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4708,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u32 Z1210 32),Z5824,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6712,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u50 Z2964 50),(R (R Z7526 u98 98) u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5015,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1397,Z6050,Z1397,Z1397⟩,⟨Z2231,Z6957,Z2231,Z2231⟩,⟨Z3184,Z7698,Z3184,Z3184⟩⟩,⟨⟨(R u77 Z660 77),Z5312,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1559 96),Z6242,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),(R Z7134 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3451,(R Z7826 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z995,Z5649,Z995,Z995⟩,⟨Z1818,Z6518,Z1818,Z1818⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7309,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3855,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1072 85),Z5694,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1922 u69 69),(R Z6566 u98 98),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7348 u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z298 u69 69),Z4839,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1281,Z5860,Z1281,Z1281⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6802,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3032,Z7549,Z3032,Z3032⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5117,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z6116,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),Z7014,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3260,(R (R Z7736 u98 98) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R Z748 u13 13),Z5493,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1607 96),Z6350,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2471 48),(R Z7204 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3527⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3875,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1133,Z5726,Z1133,Z1133⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6610 u118 118),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2838,Z7380,Z2838,Z2838⟩⟩,⟨⟨Z334,Z4892,Z334,Z334⟩,⟨Z1329,Z5960,Z1329,Z1329⟩,⟨Z2156,(R Z6847 u98 98),Z2156,Z2156⟩,⟨(R u116 Z3080 116),(R (R Z7592 u98 98) u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z562,Z5177,Z562,Z562⟩,⟨(R u85 (R u77 Z1500 77) 85),Z6156,(R u85 (R u77 Z1500 77) 85),(R u85 (R u77 Z1500 77) 85)⟩,⟨(R u77 Z2334 77),Z7060,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3328,(R (R Z7760 u98 98) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5561,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z6400,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2511 113),(R Z7239 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩⟩,⟨⟨⟨Z187,Z4468,Z187,Z187⟩,⟨(R u85 Z1187 85),Z5800,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2018,(R Z6676 u118 118),Z2018,Z2018⟩,⟨(R u113 Z2936 113),(R Z7512 u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z374,Z4972,Z374,Z374⟩,⟨Z1373,Z6020,Z1373,Z1373⟩,⟨Z2206,Z6924,Z2206,Z2206⟩,⟨Z3134,(R Z7625 u118 118),Z3134,Z3134⟩⟩,⟨⟨(R Z613 u74 74),Z5257,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1531 32),(R Z6198 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2373,(R Z7102 u118 118),Z2373,Z2373⟩,⟨Z3399,Z7796,Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5610,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6444,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7262 u74 74),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3660⟩⟩,⟨⟨⟨Z263,Z4741,Z263,Z263⟩,⟨(R u32 Z1221 32),Z5828,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z6723,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2988,(R Z7530 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5028,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1402,Z6066,Z1402,Z1402⟩,⟨Z2236,Z6968,Z2236,Z2236⟩,⟨(R Z3208 u118 118),Z7705,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5357,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u32 Z1574 32),(R Z6254 u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2410 48),(R Z7140 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3460,(R Z7847 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1016,Z5666,Z1016,Z1016⟩,⟨(R Z1844 u52 52),Z6526,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2718 113),Z7313,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1024 116),Z5677,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1863 116),(R Z6538 u98 98),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7319,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z287,Z4774,Z287,Z287⟩,⟨(R u96 Z1238 96),Z5834,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),(R Z6743 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2998 u114 114),Z7536,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z478,Z5053,Z478,Z478⟩,⟨Z1407,(R Z6084 u118 118),Z1407,Z1407⟩,⟨Z2241,(R Z6992 u98 98),Z2241,Z2241⟩,⟨Z3224,Z7711,Z3224,Z3224⟩⟩,⟨⟨(R Z694 u13 13),Z5414,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1580 32),Z6264,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),(R Z7163 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5700,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1929,Z6576,Z1929,Z1929⟩,⟨Z2821,(R (R Z7357 u98 98) u118 118),Z2821,Z2821⟩⟩,⟨⟨(R u5 Z304 5),Z4846,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R Z1304 u81 81),Z5870,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2121,(R Z6813 u118 118),Z2121,Z2121⟩,⟨Z3044,(R Z7559 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z547,Z5128,Z547,Z547⟩,⟨(R u96 Z1451 96),(R Z6130 u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),(R Z7030 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7743 u98 98) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u77 Z765 77),Z5508,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1642 32),Z6368,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2476 112),(R (R Z7210 u74 74) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3555⟩⟩,⟨⟨⟨Z176,Z3885,Z176,Z176⟩,⟨Z1166,Z5741,Z1166,Z1166⟩,⟨Z1990,Z6626,Z1990,Z1990⟩,⟨(R Z2866 u52 52),(R Z7391 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z345,Z4909,Z345,Z345⟩,⟨Z1340,Z5978,Z1340,Z1340⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6876 u118 118),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R u116 Z3093 116),Z7598,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z568,Z5198,Z568,Z568⟩,⟨(R u85 (R u77 Z1506 77) 85),Z6166,(R u85 (R u77 Z1506 77) 85),(R u85 (R u77 Z1506 77) 85)⟩,⟨(R u77 Z2340 77),Z7084,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3339,(R Z7767 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z920,Z5576,Z920,Z920⟩,⟨(R u96 Z1658 96),Z6414,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2518 113),(R Z7247 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩⟩,⟨⟨⟨Z192,Z4628,Z192,Z192⟩,⟨Z1192,Z5811,Z1192,Z1192⟩,⟨Z2024,(R Z6686 u118 118),Z2024,Z2024⟩,⟨(R u50 Z2957 50),Z7518,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z380,Z4985,Z380,Z380⟩,⟨Z1381,Z6030,Z1381,Z1381⟩,⟨Z2223,(R Z6949 u98 98),Z2223,Z2223⟩,⟨Z3154,(R Z7689 u98 98),Z3154,Z3154⟩⟩,⟨⟨(R u77 Z647 77),Z5286,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1546 96),(R Z6220 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),Z7125,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3427,(R Z7811 u118 118),Z3427,Z3427⟩⟩,⟨⟨(R Z983 u81 81),Z5629,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1800,Z6500,Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R Z7275 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3829,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1029,Z5682,Z1029,Z1029⟩,⟨(R u5 Z1880 5),(R (R Z6552 u98 98) u118 118),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2750,(R Z7327 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z291,Z4785,Z291,Z291⟩,⟨(R u96 Z1245 96),Z5845,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),(R Z6769 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,(R Z7541 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z518,Z5067,Z518,Z518⟩,⟨Z1411,Z6096,Z1411,Z1411⟩,⟨(R u48 Z2253 48),(R Z6997 u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3232,Z7716,Z3232,Z3232⟩⟩,⟨⟨(R u77 Z706 77),Z5445,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1600 96),(R Z6276 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2435 112),Z7170,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨(R Z1116 u21 21),Z5704,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1934,Z6590,Z1934,Z1934⟩,⟨Z2831,Z7363,Z2831,Z2831⟩⟩,⟨⟨(R u5 Z314 5),Z4861,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1309,Z5926,Z1309,Z1309⟩,⟨Z2134,(R Z6834 u118 118),Z2134,Z2134⟩,⟨Z3049,Z7565,Z3049,Z3049⟩⟩,⟨⟨Z554,Z5148,Z554,Z554⟩,⟨(R u96 Z1458 96),Z6138,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,(R (R Z7048 u74 74) u118 118),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7747 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5526,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),(R Z6384 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2480 112),(R Z7214 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3561⟩⟩,⟨⟨⟨Z180,Z4204,Z180,Z180⟩,⟨(R u85 Z1175 85),Z5760,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2006,Z6640,Z2006,Z2006⟩,⟨(R u113 Z2921 113),Z7493,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z349 u69 69),Z4924,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1354 u74 74),Z5994,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6903 u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3108,(R Z7607 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z590,Z5235,Z590,Z590⟩,⟨(R u85 Z1510 85),(R Z6180 u74 74),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2349 48),Z7088,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3357,Z7773,Z3357,Z3357⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5586,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1723,Z6422,Z1723,Z1723⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R (R Z7252 u74 74) u98 98) u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3644⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4652,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1203 32),Z5815,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2028,Z6700,Z2028,Z2028⟩,⟨(R u50 Z2961 50),(R Z7522 u98 98),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z403,Z4995,Z403,Z403⟩,⟨Z1394,Z6040,Z1394,Z1394⟩,⟨Z2227,(R Z6954 u118 118),Z2227,Z2227⟩,⟨Z3158,(R Z7694 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z654 77),Z5302,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1556 96),(R Z6232 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2389 112),(R Z7130 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3434,(R Z7823 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R Z988 u81 81),Z5641,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1814,Z6508,Z1814,Z1814⟩,⟨(R u116 Z2673 116),(R (R Z7285 u74 74) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3852,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u116 Z1035 116),Z5686,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1911,(R Z6560 u98 98),Z1911,Z1911⟩,⟨Z2796,Z7344,Z2796,Z2796⟩⟩,⟨⟨(R Z295 u69 69),Z4820,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5856,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z6798,Z2084,Z2084⟩,⟨(R (R Z3023 u51 51) u57 57),Z7545,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5105,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z6106,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R Z7004 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3256,(R Z7726 u118 118),Z3256,Z3256⟩⟩,⟨⟨Z742,Z5480,Z742,Z742⟩,⟨(R u96 Z1604 96),Z6286,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2457 48),(R (R Z7183 u74 74) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3512⟩⟩,⟨⟨⟨Z161,Z3869,Z161,Z161⟩,⟨(R u85 Z1126 85),Z5720,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6600,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2835,Z7375,Z2835,Z2835⟩⟩,⟨⟨Z331,Z4878,Z331,Z331⟩,⟨Z1316,Z5954,Z1316,Z1316⟩,⟨Z2145,(R Z6844 u98 98),Z2145,Z2145⟩,⟨Z3075,(R Z7588 u98 98),Z3075,Z3075⟩⟩,⟨⟨Z559,Z5160,Z559,Z559⟩,⟨(R (R Z1490 u13 13) u21 21),(R Z6150 u118 118),(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u77 Z2330 77),Z7057,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3320,(R Z7752 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5557,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z6392,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2484 112),(R Z7224 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3589⟩⟩,⟨⟨⟨Z184,Z4452,Z184,Z184⟩,⟨Z1181,Z5796,Z1181,Z1181⟩,⟨Z2014,Z6648,Z2014,Z2014⟩,⟨(R u113 Z2930 113),Z7498,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z354,Z4942,Z354,Z354⟩,⟨(R Z1358 u74 74),(R Z6012 u118 118),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2203,(R (R Z6912 u74 74) u118 118),Z2203,Z2203⟩,⟨(R (R Z3126 u53 53) u57 57),Z7616,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z601,Z5250,Z601,Z601⟩,⟨(R u32 Z1521 32),(R (R Z6194 u74 74) u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),Z7093,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,(R Z7789 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z936,Z5596,Z936,Z936⟩,⟨(R (R Z1734 u2 2) u33 33),Z6436,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z7256 u74 74) u98 98),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4720,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u32 Z1216 32),Z5825,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z6717,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,(R Z7527 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z5022,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,Z6058,Z1399,Z1399⟩,⟨Z2232,Z6958,Z2232,Z2232⟩,⟨Z3190,(R Z7700 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u77 Z663 77),Z5333,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1560 96),Z6244,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),(R Z7135 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,(R Z7843 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z997,Z5652,Z997,Z997⟩,⟨Z1820,Z6520,Z1820,Z1820⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7310 u98 98),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3856,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1077 85),Z5695,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1923 u69 69),(R Z6568 u98 98),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7352,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z299,Z4840,Z299,Z299⟩,⟨Z1286,Z5862,Z1286,Z1286⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6803,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z7550,Z3035,Z3035⟩⟩,⟨⟨Z539,Z5118,Z539,Z539⟩,⟨(R u96 Z1444 96),Z6118,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),(R Z7017 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3261,(R Z7738 u98 98),Z3261,Z3261⟩⟩,⟨⟨Z749,Z5499,Z749,Z749⟩,⟨(R u96 Z1608 96),Z6358,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2472 112),(R (R Z7205 u74 74) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3876,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1138,Z5727,Z1138,Z1138⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6612 u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2839,Z7381,Z2839,Z2839⟩⟩,⟨⟨Z335,Z4898,Z335,Z335⟩,⟨Z1333,(R Z5964 u74 74),Z1333,Z1333⟩,⟨Z2162,(R Z6858 u118 118),Z2162,Z2162⟩,⟨Z3082,(R Z7593 u98 98),Z3082,Z3082⟩⟩,⟨⟨Z563,Z5189,Z563,Z563⟩,⟨(R u85 Z1501 85),Z6158,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u77 Z2336 77),(R Z7063 u118 118),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3331,(R (R Z7761 u98 98) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z883,Z5563,Z883,Z883⟩,⟨(R u96 Z1654 96),Z6406,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2512 113),(R Z7240 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩⟩,⟨⟨⟨Z188,Z4492,Z188,Z188⟩,⟨(R u85 Z1188 85),Z5801,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2019,(R Z6678 u118 118),Z2019,Z2019⟩,⟨(R u113 Z2937 113),Z7513,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z375,Z4979,Z375,Z375⟩,⟨Z1374,Z6022,Z1374,Z1374⟩,⟨Z2209,(R Z6927 u118 118),Z2209,Z2209⟩,⟨Z3146,(R Z7626 u118 118),Z3146,Z3146⟩⟩,⟨⟨(R Z614 u74 74),Z5271,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1532 32),(R Z6200 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),Z7104,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3412,(R Z7798 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5618,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6448,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2612 113),(R (R Z7267 u74 74) u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3663⟩⟩,⟨⟨⟨Z267,Z4745,Z267,Z267⟩,⟨(R u96 Z1229 96),Z5829,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R Z6726 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),Z7531,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u65 Z452 65),Z5030,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,Z6070,Z1403,Z1403⟩,⟨Z2237,(R Z6982 u98 98),Z2237,Z2237⟩,⟨(R Z3210 u118 118),(R Z7707 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z5362,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u32 Z1575 32),(R Z6256 u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),Z7145,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3462⟩,⟨⟨Z1017,Z5671,Z1017,Z1017⟩,⟨(R u116 Z1850 116),Z6528,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2719 113),(R Z7315 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1025 116),Z5678,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1864 116),(R Z6540 u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u50 Z2745 50),(R Z7322 u98 98),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z288,Z4775,Z288,Z288⟩,⟨(R u96 Z1241 96),Z5836,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R (R Z6754 u74 74) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,Z7537,Z2999,Z2999⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5056,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1408,Z6086,Z1408,Z1408⟩,⟨(R u48 Z2243 48),(R Z6993 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3225,(R Z7713 u118 118),Z3225,Z3225⟩⟩,⟨⟨(R Z695 u13 13),Z5417,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1581 32),Z6266,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2432 112),(R Z7164 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5701,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1930,(R Z6582 u118 118),Z1930,Z1930⟩,⟨Z2822,(R Z7359 u98 98),Z2822,Z2822⟩⟩,⟨⟨Z308,Z4848,Z308,Z308⟩,⟨(R Z1305 u81 81),Z5871,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2130,Z6817,Z2130,Z2130⟩,⟨Z3046,(R Z7560 u118 118),Z3046,Z3046⟩⟩,⟨⟨Z548,Z5129,Z548,Z548⟩,⟨(R u96 Z1452 96),(R Z6132 u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),(R Z7039 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7744 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z767,Z5511,Z767,Z767⟩,⟨(R u96 Z1643 96),Z6370,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2477 112),(R Z7211 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3557⟩⟩,⟨⟨⟨Z177,Z4072,Z177,Z177⟩,⟨Z1167,Z5742,Z1167,Z1167⟩,⟨Z1993,Z6628,Z1993,Z1993⟩,⟨(R u116 Z2872 116),Z7490,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z346,Z4911,Z346,Z346⟩,⟨Z1342,Z5986,Z1342,Z1342⟩,⟨(R Z2185 u74 74),Z6887,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u116 Z3098 116),(R Z7600 u118 118),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z569,Z5201,Z569,Z569⟩,⟨(R u85 Z1507 85),Z6168,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u77 Z2341 77),(R Z7085 u98 98),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3341,Z7769,Z3341,Z3341⟩⟩,⟨⟨Z921,Z5583,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R Z7248 u74 74) u98 98),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3633⟩⟩,⟨⟨⟨Z193,Z4632,Z193,Z193⟩,⟨Z1193,Z5812,Z1193,Z1193⟩,⟨Z2025,(R Z6688 u118 118),Z2025,Z2025⟩,⟨Z2958,Z7519,Z2958,Z2958⟩⟩,⟨⟨Z386,Z4989,Z386,Z386⟩,⟨Z1388,(R Z6034 u74 74),Z1388,Z1388⟩,⟨Z2224,Z6950,Z2224,Z2224⟩,⟨Z3155,(R Z7690 u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u77 Z648 77),Z5289,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1547 96),(R Z6222 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2386 112),Z7126,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3428,Z7812,Z3428,Z3428⟩⟩,⟨⟨(R Z984 u81 81),Z5630,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1809,Z6502,Z1809,Z1809⟩,⟨(R u113 Z2617 113),(R Z7276 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1030 116),Z5683,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6554 u98 98),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2754,Z7328,Z2754,Z2754⟩⟩,⟨⟨Z292,Z4792,Z292,Z292⟩,⟨(R u96 Z1247 96),Z5849,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z6795,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,Z7542,Z3018,Z3018⟩⟩,⟨⟨Z519,Z5078,Z519,Z519⟩,⟨Z1412,Z6100,Z1412,Z1412⟩,⟨(R u48 Z2254 48),(R Z6998 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,(R Z7723 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R u77 Z707 77),Z5453,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1601 96),Z6280,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2436 112),(R Z7174 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3506⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,⟨Z1121,Z5705,Z1121,Z1121⟩,⟨Z1943,Z6592,Z1943,Z1943⟩,⟨Z2832,(R Z7365 u118 118),Z2832,Z2832⟩⟩,⟨⟨(R u5 Z315 5),Z4862,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1310,(R Z5934 u118 118),Z1310,Z1310⟩,⟨Z2135,(R Z6839 u98 98),Z2135,Z2135⟩,⟨Z3050,Z7566,Z3050,Z3050⟩⟩,⟨⟨Z555,Z5150,Z555,Z555⟩,⟨Z1463,Z6140,Z1463,Z1463⟩,⟨(R Z2318 u13 13),(R Z7049 u74 74),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7749 u98 98) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5529,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z6386,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2481 112),(R (R Z7217 u74 74) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3564⟩⟩,⟨⟨⟨Z181,Z4424,Z181,Z181⟩,⟨(R u85 Z1177 85),Z5785,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2007,Z6642,Z2007,Z2007⟩,⟨(R u113 Z2924 113),Z7494,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4927,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1355,Z5996,Z1355,Z1355⟩,⟨Z2189,(R Z6904 u74 74),Z2189,Z2189⟩,⟨Z3109,(R Z7613 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z591,Z5237,Z591,Z591⟩,⟨(R u77 Z1511 77),(R Z6182 u74 74),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2350 48),(R Z7090 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3359,Z7774,Z3359,Z3359⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5589,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u50 Z1724 50),Z6424,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z7253 u74 74) u98 98),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3645⟩⟩,⟨⟨⟨Z247,Z4664,Z247,Z247⟩,⟨(R u32 Z1206 32),Z5816,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2029,Z6704,Z2029,Z2029⟩,⟨Z2962,(R Z7523 u98 98),Z2962,Z2962⟩⟩,⟨⟨Z404,Z5001,Z404,Z404⟩,⟨Z1395,Z6046,Z1395,Z1395⟩,⟨Z2229,Z6955,Z2229,Z2229⟩,⟨Z3163,(R Z7695 u98 98),Z3163,Z3163⟩⟩,⟨⟨(R u77 Z656 77),Z5307,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1557 96),Z6238,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2390 112),(R (R Z7132 u98 98) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3436,(R Z7824 u118 118),Z3436,Z3436⟩⟩,⟨⟨Z989,Z5645,Z989,Z989⟩,⟨Z1815,(R Z6514 u118 118),Z1815,Z1815⟩,⟨(R u116 Z2674 116),(R (R Z7286 u74 74) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3853,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,Z5687,Z1036,Z1036⟩,⟨(R Z1919 u69 69),(R Z6562 u98 98),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2797,Z7345,Z2797,Z2797⟩⟩,⟨⟨(R Z296 u69 69),Z4825,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5857,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6799,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7547 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5109,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z6108,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),Z7009,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3258,(R Z7733 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R Z746 u13 13),Z5483,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1605 96),Z6288,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2462 48),(R Z7185 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3514⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3873,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z5723,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6602,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2836,Z7376,Z2836,Z2836⟩⟩,⟨⟨Z332,Z4880,Z332,Z332⟩,⟨Z1317,Z5956,Z1317,Z1317⟩,⟨Z2146,(R Z6845 u98 98),Z2146,Z2146⟩,⟨(R Z3077 u52 52),(R Z7589 u98 98),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z560,Z5163,Z560,Z560⟩,⟨(R u85 Z1497 85),(R Z6152 u118 118),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u77 Z2331 77),(R Z7058 u98 98),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3322,(R Z7753 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5558,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z6396,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2485 112),(R Z7225 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3595⟩⟩,⟨⟨⟨Z185,Z4460,Z185,Z185⟩,⟨(R u85 Z1185 85),Z5797,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2015,Z6652,Z2015,Z2015⟩,⟨(R u113 Z2933 113),Z7499,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z356,Z4945,Z356,Z356⟩,⟨(R Z1359 u74 74),Z6016,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2204,Z6918,Z2204,Z2204⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7623 u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z611,Z5252,Z611,Z611⟩,⟨(R u32 Z1522 32),(R (R Z6195 u74 74) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),Z7094,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,(R Z7790 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5597,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1765,Z6440,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7258 u74 74),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3652⟩⟩,⟨⟨⟨Z261,Z4732,Z261,Z261⟩,⟨(R u32 Z1218 32),Z5826,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),Z6718,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u50 Z2966 50),(R Z7528 u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u65 Z447 65),Z5025,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R Z6062 u98 98),Z1400,Z1400⟩,⟨Z2233,(R Z6961 u98 98),Z2233,Z2233⟩,⟨(R Z3206 u118 118),Z7702,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z5342,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1561 96),Z6250,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),(R Z7136 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,(R Z7844 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z1014 u52 52),Z5658,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1822,Z6522,Z1822,Z1822⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7311,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3857,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1083 85),Z5696,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1924,Z6570,Z1924,Z1924⟩,⟨Z2815,(R Z7353 u98 98),Z2815,Z2815⟩⟩,⟨⟨Z300,Z4841,Z300,Z300⟩,⟨Z1293,Z5864,Z1293,Z1293⟩,⟨Z2110,Z6804,Z2110,Z2110⟩,⟨Z3037,Z7551,Z3037,Z3037⟩⟩,⟨⟨Z541,Z5120,Z541,Z541⟩,⟨(R u96 Z1445 96),Z6120,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),(R Z7027 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3262,(R Z7739 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u77 Z761 77),Z5501,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1624,(R Z6362 u98 98),Z1624,Z1624⟩,⟨(R u112 Z2473 112),(R Z7206 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3531⟩⟩,⟨⟨⟨Z173,Z3877,Z173,Z173⟩,⟨(R Z1147 u118 118),Z5730,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1977,Z6616,Z1977,Z1977⟩,⟨Z2843,(R Z7388 u118 118),Z2843,Z2843⟩⟩,⟨⟨Z336,Z4900,Z336,Z336⟩,⟨Z1335,Z5966,Z1335,Z1335⟩,⟨Z2165,Z6861,Z2165,Z2165⟩,⟨(R u116 Z3086 116),(R Z7594 u98 98),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z564,Z5192,Z564,Z564⟩,⟨(R u77 Z1502 77),Z6160,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u77 Z2337 77),Z7065,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3333,(R (R Z7762 u98 98) u118 118),Z3333,Z3333⟩⟩,⟨⟨(R u50 Z896 50),Z5564,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1655 96),Z6408,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2513 113),(R Z7241 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩⟩,⟨⟨⟨Z189,Z4496,Z189,Z189⟩,⟨(R u85 Z1189 85),Z5805,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2021,(R Z6680 u118 118),Z2021,Z2021⟩,⟨(R u113 Z2939 113),Z7514,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z377,Z4981,Z377,Z377⟩,⟨Z1375,Z6024,Z1375,Z1375⟩,⟨Z2217,Z6929,Z2217,Z2217⟩,⟨Z3147,Z7631,Z3147,Z3147⟩⟩,⟨⟨Z616,Z5278,Z616,Z616⟩,⟨(R u32 Z1533 32),(R Z6202 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),(R Z7118 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3418,(R Z7808 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z967,Z5621,Z967,Z967⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6494 u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R Z7270 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3665⟩⟩,⟨⟨⟨Z284,Z4758,Z284,Z284⟩,⟨(R u96 Z1232 96),Z5830,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z6734,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),Z7532,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z471,Z5043,Z471,Z471⟩,⟨Z1404,Z6074,Z1404,Z1404⟩,⟨Z2238,(R Z6987 u118 118),Z2238,Z2238⟩,⟨Z3211,Z7708,Z3211,Z3211⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z5375,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u32 Z1576 32),Z6258,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),(R Z7147 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3465⟩,⟨⟨Z1018,Z5673,Z1018,Z1018⟩,⟨(R u116 Z1852 116),Z6532,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7316,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33850 ok33850)
