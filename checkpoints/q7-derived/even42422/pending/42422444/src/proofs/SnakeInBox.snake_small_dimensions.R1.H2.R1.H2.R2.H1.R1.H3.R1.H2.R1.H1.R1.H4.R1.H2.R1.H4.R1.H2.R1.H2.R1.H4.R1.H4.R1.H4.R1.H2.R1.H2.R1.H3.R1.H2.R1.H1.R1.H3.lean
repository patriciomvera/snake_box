import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33033 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 15906218155) (lf 9298140907827865796680) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162635) (lf 1099009158747635745) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203773255855) (lf 90165456814116) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 13758734481) (lf 9298113859841822457880) (lf 13758734481) (lf 13758734481)) (node (lf 31339638579237) (lf 141300800765985) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 909801897023062024) (lf 16174948559) (lf 16174948559)) (node (lf 136905775456473) (lf 7305793452179133595690) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320454280) (lf 9298275998224501112872) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1126004373065261226) (lf 1157532866709061658) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 51133398278219) (lf 891790797048430606) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056881) (lf 1108016358136594482) (lf 1056881) (lf 1056881))) (node (node (lf 95668787273862) (lf 9150539922645040398388) (lf 95668787273862) (lf 95668787273862)) (node (lf 117111478853765) (lf 141300532297778) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810641) (lf 1126010965704917012) (lf 1810641) (lf 1810641)) (lf 3457325))) (node (node (node (lf 13355835527) (lf 3244399) (lf 13355835527) (lf 13355835527)) (node (lf 61027123585039) (lf 9298140910026889052236) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906513101) (lf 74770146295816) (lf 15906513101) (lf 15906513101)) (node (lf 132507192107241) (lf 1044925280483426340) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1215997190170869775) (lf 9298077834343338311710) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1499191) (lf 141296371646472) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 78068681179150) (lf 64327135158341) (lf 64327135158341)) (node (lf 67627146502203) (lf 1062942977796227114) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 10478164998020239958042) (lf 9371864818334892130348) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058221) (lf 882795695575695396) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 1071941381091704852) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178761) (lf 1126007667170099268) (lf 3178761) (lf 3178761))) (node (node (lf 89464347826477860678565896) (lf 9150512902146787754038) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117661570236615) (lf 891820487016497220) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621361843598065704) (lf 8560027925209495666714) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473729))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (node (lf 7010555477762724118670) (lf 9371927887421373104206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104501263) (lf 7305649318299359805448) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528305913909) (lf 1062940778772709414) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035389090458612408328) (lf 7379517376979811090472) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 3825639465) (lf 78070828769294) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907539) (lf 738668407570071566) (lf 65427317907539) (lf 65427317907539)) (node (lf 68727329366109) (lf 1107993268392067122) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12819095695) (lf 8855274920576303972398) (lf 12819095695) (lf 12819095695)) (node (lf 12819325103) (lf 765703206922960934) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 882798990016725012) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 1098989367538106442) (lf 3490073) (lf 3490073))) (node (node (lf 8560081976655523119240) (lf 9371864826031473524794) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877768) (lf 141300532396102) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255266859) (lf 1125984577425653786) (lf 8255266859) (lf 8255266859)) (lf 3424585))) (node (node (node (lf 10403045515) (lf 3473789) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 9298239994716249522262) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 9224137723566407106568) (lf 131405532684431) (lf 131405532684431)) (node (lf 1684415537855774774) (lf 1071947978161930278) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14429708441) (lf 8855355982071061905448) (lf 14429708441) (lf 14429708441)) (node (lf 34638576115739) (lf 141300398063636) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385241) (lf 9224137726864941989902) (lf 5973385241) (lf 5973385241)) (node (lf 69827243728959) (lf 1126010965704917042) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 95119098552453) (lf 9150548926545760272430) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548465) (lf 1157562554328760358) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 134148203626516) (lf 17114587355) (lf 17114587355)) (lf 3326245)) (node (node (lf 102266259726474) (lf 9298276008120105762874) (lf 102266259726474) (lf 102266259726474)) (node (lf 8560262142083443753096) (lf 130849266352161) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957301805228) (lf 1107970178647998490) (lf 131957301805228) (lf 131957301805228)) (lf 3391829)))) (node (node (node (node (lf 1122437) (lf 3228003) (lf 1122437) (lf 1122437)) (node (lf 15906349229) (lf 9372026963314640552008) (lf 15906349229) (lf 15906349229)) (node (lf 12249052440094493458500) (lf 1157560360539963508) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1144046262788145326) (lf 1098968476816916516) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 13758734493) (lf 9371783744745506291740) (lf 13758734493) (lf 13758734493)) (node (lf 64324987412517) (lf 141303216980001) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 1044909887320637448) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302812360920) (lf 8781532978078582079530) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6107389979) (lf 8855220876281263800364) (lf 6107389979) (lf 6107389979)) (node (lf 4094124077) (lf 1157552657918656538) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 1044913185855520782) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105585) (lf 1126035154961088562) (lf 2105585) (lf 2105585))) (node (node (lf 26940786663461) (lf 9298140896832749518900) (lf 26940786663461) (lf 26940786663461)) (node (lf 112163609419908) (lf 5503336481) (lf 112163609419908) (lf 112163609419908)) (node (lf 1777825) (lf 134148203888660) (lf 1777825) (lf 1777825)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 9372026965513663807564) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 1125974681820758024) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057856689) (lf 9224443983734231646244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113809185431687) (lf 8855419026968287068190) (lf 113809185431687) (lf 113809185431687)) (node (lf 65424633258023) (lf 1157559253780561928) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 1044913185855012878) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114833147) (lf 1125993373518938154) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730843) (lf 9371873825534146887724) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091053) (lf 1157533966891794468) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 90165456699412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 1044943972181098566) (lf 3211535) (lf 3211535))) (node (node (lf 128104447402149) (lf 9150548930943806783542) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 107762944720964) (lf 1646665) (lf 1646665)) (node (lf 136355549880488) (lf 8707610884998695272474) (lf 136355549880488) (lf 136355549880488)) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 8781505959783715618958) (lf 9372062995410194464846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967755) (lf 7453232278088559411208) (lf 131405666967755) (lf 131405666967755)) (node (lf 1675405039931916340) (lf 882796791933206566) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 97316511015049) (lf 7379535391378320605224) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639513) (lf 1157554856136638478) (lf 8120639513) (lf 8120639513)) (node (lf 14564384967) (lf 8560027918612425900046) (lf 14564384967) (lf 14564384967)) (node (lf 114852675792889672121417788) (lf 1044943972181000242) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270361) (lf 8855337970971087274030) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 882796790993436705) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1062942977795899412) (lf 16980353181) (lf 16980353181)) (node (lf 3440925) (lf 9224444004624952574026) (lf 3440925) (lf 3440925))) (node (node (lf 1400875) (lf 9371873833230728282170) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 1157559257941311558) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478765) (lf 8781532969282489057306) (lf 68726792478765) (lf 68726792478765)) (lf 3162443))) (node (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 11879686289) (lf 9150666044325327929434) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125265038) (lf 74772294025224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140204310192311) (lf 8781713119864653971494) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429905055) (lf 8855364989270316662824) (lf 14429905055) (lf 14429905055)) (node (lf 67623924949019) (lf 17247649812) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 78070828908558) (lf 14564384981) (lf 14564384981)) (node (lf 69826975227967) (lf 134148203888690) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 98967322140804) (lf 9298239972726016966702) (lf 98967322140804) (lf 98967322140804)) (node (lf 2105529) (lf 1157533967294447658) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 1062957271447273492) (lf 14966972575) (lf 14966972575)) (lf 3309863)) (node (node (lf 59927477723179) (lf 8855355999663247949896) (lf 59927477723179) (lf 59927477723179)) (node (lf 58829979623499) (lf 141303619682386) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 747687703600218148) (lf 69826572574827) (lf 69826572574827)) (lf 3359063)))) (node (node (node (node (lf 1613957) (lf 3178857) (lf 1613957) (lf 1613957)) (node (lf 61026184060971) (lf 8855365009061525962828) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432139) (lf 6051171642093026263048) (lf 14027432139) (lf 14027432139)) (node (lf 62129856946257) (lf 8707745998485074772004) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828892453732490) (lf 9150666010240467468316) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 93089501971846011145191444) (lf 693629111620550664) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 50033618231379) (lf 1107960283043348488) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979483) (lf 891806190211219498) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073885339) (lf 9150395803058917769260) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107765) (lf 1157560354500165658) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 8781695092272004923406) (lf 67626072629275) (lf 67626072629275)) (node (lf 3318163) (lf 8781541999571487998020) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663433) (lf 8043618185729653817398) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834058006599) (lf 127552006717490) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1071986461069115412) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218744414351) (lf 8043744299713359953998) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 7305604282303086018568) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818463007429755056) (lf 8560054953404329705510) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6420178585566483398790) (lf 9372080983420424912926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669479) (lf 738678859104550926) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 7231817309306648477710) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067032763) (lf 9224443987032766529578) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10551960966121102983182) (lf 9150666019036560490540) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 8523341883) (lf 1044925280483049505) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 882796790993436692) (lf 6241820749) (lf 6241820749)) (node (lf 3408145) (lf 1107994367903809606) (lf 3408145) (lf 3408145))) (node (node (lf 128105521160359) (lf 9372026953419035902006) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1157554859760517188) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 882790193923768346) (lf 7449976939) (lf 7449976939)) (lf 3293509))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719377) (lf 9298239993616737894484) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 9224119709167897591816) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023543) (lf 8781541983078813581350) (lf 2023543) (lf 2023543))) (node (node (lf 679957) (lf 9297996775047603634216) (lf 679957) (lf 679957)) (node (lf 16711622839) (lf 1157562552718147598) (lf 16711622839) (lf 16711622839)) (node (lf 16577716439) (lf 747675608972312590) (lf 16577716439) (lf 16577716439)) (node (lf 139105067180221) (lf 1107994367903711282) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319065) (lf 9298077843139431333934) (lf 1319065) (lf 1319065)) (node (lf 516157) (lf 141298384912422) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 1125993373518610452) (lf 8523604059) (lf 8523604059)) (node (lf 3473695) (lf 1126027458379579474) (lf 3473695) (lf 3473695))) (node (node (lf 1342130966965354539) (lf 9371909862027747311674) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 119310502125705) (lf 1157552661139882058) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722466349) (lf 8781541976481743814682) (lf 62129722466349) (lf 62129722466349)) (lf 3342667))) (node (node (node (lf 11611119755) (lf 9371783738148436525072) (lf 11611119755) (lf 11611119755)) (node (lf 16174686353) (lf 9372081016405773746266) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 1098953083654127624) (lf 5436448841) (lf 5436448841)) (node (lf 66528440295513) (lf 909820588183666730) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117659959279750) (lf 9150548923247225389096) (lf 117659959279750) (lf 117659959279750)) (node (lf 103916399583387) (lf 141303619682324) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368585) (lf 1098956382189010958) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824415) (lf 1071984262045827122) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1324087980348211239) (lf 9372080992216517935150) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1613893) (lf 1157554858015686698) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 1071965570347876372) (lf 729169) (lf 729169)) (lf 3522857)) (node (node (lf 97318390292645) (lf 8855365006862502707272) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246157188956235) (lf 1157555961688080488) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129856700463) (lf 7305676355290286866468) (lf 62129856700463) (lf 62129856700463)) (lf 3391835)))) (node (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 9298113888429124780108) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629963) (lf 9002650693891923230728) (lf 130306960629963) (lf 130306960629963)) (node (lf 111225898279995991999184944) (lf 9002902910864219226148) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 25840603766799) (lf 7600842271570151194654) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524836) (lf 1157533965012746248) (lf 103366442524836) (lf 103366442524836)) (node (lf 1522266157846528083) (lf 9003083039456151584776) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727731871803) (lf 909820588720734250) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981871590655615114) (lf 7527172396562072010796) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685107381) (lf 90163309215777) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139035) (lf 882790193923571732) (lf 138003542139035) (lf 138003542139035)) (node (lf 3482023) (lf 1062957271447388228) (lf 3482023) (lf 3482023))) (node (node (lf 57727112224777) (lf 9371846809433940754486) (lf 57727112224777) (lf 57727112224777)) (node (lf 179226167328839) (lf 141303619682354) (lf 179226167328839) (lf 179226167328839)) (node (lf 66527500509225) (lf 738675004639838234) (lf 66527500509225) (lf 66527500509225)) (lf 3350935))) (node (node (node (lf 110510650499207) (lf 3277173) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384971407) (lf 9371909873022863589454) (lf 131403384971407) (lf 131403384971407)) (node (lf 61029271330891) (lf 9224065665972369047560) (lf 61029271330891) (lf 61029271330891)) (node (lf 16779231476) (lf 891803990382493734) (lf 16779231476) (lf 16779231476))) (node (node (lf 7600842271574514024582) (lf 7895990182247599030312) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1107989974287311014) (lf 882794047180668942) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098999269854716100) (lf 8781343811501069385742) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2072701) (lf 1044942872669356082) (lf 2072701) (lf 2072701))) (node (node (lf 10671579279) (lf 7896026214343152943150) (lf 10671579279) (lf 10671579279)) (node (lf 4228243487) (lf 1157559255659610148) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 1062940778772611092) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 9224444002425929318470) (lf 3522833) (lf 3522833))) (node (node (lf 128104447385737) (lf 9298059835337991585850) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 1157562556342026308) (lf 48933166948361) (lf 48933166948361)) (node (lf 8255299691) (lf 1044919782925025306) (lf 8255299691) (lf 8255299691)) (lf 3227975))) (node (node (node (lf 1171595) (lf 3375485) (lf 1171595) (lf 1171595)) (node (lf 3288670225) (lf 8855419057754612645974) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 8560054936911655288840) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826975031351) (lf 8781559997477323096102) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5704687637) (lf 7896107275837910876200) (lf 5704687637) (lf 5704687637)) (node (lf 16711622809) (lf 3355713556) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 7305676343195658960910) (lf 5973401673) (lf 5973401673)) (node (lf 9445872510601273245884) (lf 1062960569982206002) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 160531650773029) (lf 8855364992568851546158) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564857) (lf 1071947979437228070) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 5503336468) (lf 8523604047) (lf 8523604047)) (node (lf 3195173) (lf 1099009158747635794) (lf 3195173) (lf 3195173))) (node (node (lf 837765199746654346) (lf 9371927876426256826426) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595131529) (lf 1157560357721391178) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749316948012) (lf 1044919782925287450) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3457359))) (node (node (node (lf 11611021445) (lf 9372026932528314974224) (lf 11611021445) (lf 11611021445)) (node (lf 3959857203) (lf 9372081032898448162936) (lf 3959857203) (lf 3959857203)) (node (lf 5436416017) (lf 8560172030501967134728) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950812216) (lf 1071950177184923690) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774792) (lf 9298140890235679752232) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 138001528610987) (lf 1157518573057687578) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 882783597793673230) (lf 14564270233) (lf 14564270233)) (node (lf 2105473) (lf 1099008059235991602) (lf 2105473) (lf 2105473))) (node (node (lf 100617059377319) (lf 9371864822732938641460) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521434181) (lf 1157562554597195818) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 111056177938452) (lf 1827033) (lf 1827033)) (lf 3309867)) (node (node (lf 11611234469) (lf 9150548940839411433544) (lf 11611234469) (lf 11611234469)) (node (lf 119860459298954) (lf 1157555961956515948) (lf 119860459298954) (lf 119860459298954)) (node (lf 13503521126143666798638) (lf 8781415881189735350308) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3408225))))) (node (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 15906250925) (lf 9371927884122838220872) (lf 15906250925) (lf 15906250925)) (node (lf 51132458688581) (lf 1157559260625666158) (lf 51132458688581) (lf 51132458688581)) (node (lf 139654084813006) (lf 1044925280483164196) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 11611119749) (lf 9372026936926361485336) (lf 11611119749) (lf 11611119749)) (node (lf 33538661834789) (lf 17247649825) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 8707773004689676255240) (lf 14027448465) (lf 14027448465)) (node (lf 136905775456441) (lf 882798990956462122) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 9372062974519473537064) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261210) (lf 1157536165243994138) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978123) (lf 8781541969884674048014) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105599) (lf 1126030756914511922) (lf 2105599) (lf 2105599))) (node (node (lf 100066833784966) (lf 9298113875234985246772) (lf 100066833784966) (lf 100066833784966)) (node (lf 117111747289221) (lf 111055640870945) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105565) (lf 127550328815636) (lf 2105565) (lf 2105565)) (lf 3506477))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 97318524510375) (lf 9371927886321861476428) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832738501) (lf 909801896485748744) (lf 14832738501) (lf 14832738501)) (node (lf 132507192107185) (lf 1062939679261343780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1216014783430656015) (lf 9371864810638310735902) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 65424767508531) (lf 1157552656710696968) (lf 65424767508531) (lf 65424767508531)) (node (lf 46734814781461) (lf 882783596853755918) (lf 46734814781461) (lf 46734814781461)) (node (lf 13946306041455445884986) (lf 1071950177185185834) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 10478164998020239958036) (lf 7896134299634698403884) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12685058205) (lf 1157532867380150308) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967399051466) (lf 765702099425329172) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211529) (lf 9003083072441500418116) (lf 3211529) (lf 3211529))) (node (node (lf 97318121824421) (lf 9371873831031705026614) (lf 97318121824421) (lf 97318121824421)) (node (lf 113263121064070) (lf 1157533969039278148) (lf 113263121064070) (lf 113263121064070)) (node (lf 132506789159081) (lf 747682203894595610) (lf 132506789159081) (lf 132506789159081)) (lf 3506497))) (node (node (node (lf 110510650499205) (lf 3277175) (lf 110510650499205) (lf 110510650499205)) (node (lf 8781505959783715651750) (lf 9150666037728258162766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197523471) (lf 738665111182671880) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 1071947978161668134) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956873) (lf 8855256902879259574312) (lf 9731956873) (lf 9731956873)) (node (lf 3825639449) (lf 78073983287310) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 7231862345302922264590) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366077) (lf 1126007667169984562) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843104910) (lf 9297996778346138517550) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 1157518573862993958) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 891806189405683732) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 1126010965704982602) (lf 3522841) (lf 3522841))) (node (node (lf 8560118005452542083208) (lf 8043708259921224646714) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485861384) (lf 1157552660871446598) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7181262891) (lf 7305793443383040573466) (lf 7181262891) (lf 7181262891)) (lf 3457353))) (node (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 9298276023513268551766) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 882780298319118344) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 1098969576328806438) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175623) (lf 9298077839840896450600) (lf 12282175623) (lf 12282175623)) (node (lf 67624193450035) (lf 141300532297748) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901705) (lf 882783596854001678) (lf 8120901705) (lf 8120901705)) (node (lf 69827243663455) (lf 127550328815666) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 99517145063557) (lf 9371909855430677545006) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548449) (lf 93469293297706) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 135247849472020) (lf 14967038159) (lf 14967038159)) (lf 3162407)) (node (node (lf 1417261) (lf 9372062984415078187066) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 130852689133650) (lf 1663051) (lf 1663051)) (node (lf 138554371571884) (lf 8781695098869074690074) (lf 138554371571884) (lf 138554371571884)) (lf 3424597)))) (node (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 9298276015816687157320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285802504260) (lf 1157562559563251828) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139654017433774) (lf 7305793448880598712356) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 774704907479498884) (lf 9150485866255372320796) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 64324987412501) (lf 141303753916449) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 1062924286098554888) (lf 16174948553) (lf 16174948553)) (node (lf 9445854497302812229816) (lf 9002893906963499352106) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 9297942734051098345516) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107771) (lf 1157554856941944858) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 1062927584633438222) (lf 67626072694859) (lf 67626072694859)) (node (lf 3187075) (lf 891820483862380612) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174565) (lf 9150666023434607001652) (lf 31338833174565) (lf 31338833174565)) (node (lf 116561655931012) (lf 10805198898) (lf 116561655931012) (lf 116561655931012)) (node (lf 2105553) (lf 135247849734164) (lf 2105553) (lf 2105553)) (lf 3473717))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221927) (lf 9298276018015710412876) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 6125012661583527231496) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014928) (lf 765703199473877030) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 113811198713999) (lf 9150666011339979096094) (lf 113811198713999) (lf 113811198713999)) (node (lf 65425170161703) (lf 1157560353292206088) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400632852) (lf 1071934784021889038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204713140443) (lf 9224416965435002257450) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 990895282853224602) (lf 8855419034664868462636) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091037) (lf 1157536165915082788) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 1071946878649925652) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 1062958370959016006) (lf 3244303) (lf 3244303))) (node (node (lf 97318121824393) (lf 9371909859828724056118) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 107760797237316) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957033337000) (lf 8781397861293667696666) (lf 131957033337000) (lf 131957033337000)) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 3473785) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959233624260750) (lf 9372081009808703979598) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300559) (lf 747672310437429256) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407238955171892) (lf 8560172046994641551398) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674638256168252850312) (lf 8043618178033072422952) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 1157555955648282638) (lf 12416639157) (lf 12416639157)) (node (lf 16577667287) (lf 6272640660667535507470) (lf 16577667287) (lf 16577667287)) (node (lf 114852675792886373586534460) (lf 1062958370958917682) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270353) (lf 9150485876150976970798) (lf 270353) (lf 270353)) (node (lf 17114325175) (lf 1157532867514368038) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1071950177184858132) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 1062977062656868434) (lf 3473693) (lf 3473693))) (node (node (lf 32438747504683) (lf 9371900854828492554298) (lf 32438747504683) (lf 32438747504683)) (node (lf 110514274869385) (lf 1157560357452955718) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930564993069) (lf 9002893898167406329882) (lf 59930564993069) (lf 59930564993069)) (lf 3195211))) (node (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 16174686381) (lf 9298239996915272777818) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 1044909887320375304) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371592886) (lf 9224443984833743274022) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100066162573446) (lf 9150512894450206359592) (lf 100066162573446) (lf 100066162573446)) (node (lf 67623924883483) (lf 141302814277652) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384969) (lf 1044913185855258638) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634747998) (lf 135247849734194) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 98967590576260) (lf 9372026949020989390894) (lf 98967590576260) (lf 98967590576260)) (node (lf 2105521) (lf 1157536166317735978) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 909835981346619412) (lf 17114587295) (lf 17114587295)) (lf 3326247)) (node (node (lf 11068316686594672508964) (lf 9150503904843137646664) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12175328519692063703115) (lf 141303753916498) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129856929839) (lf 8781397866791225835556) (lf 62129856929839) (lf 62129856929839)) (lf 3408215)))) (node (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060943) (lf 9298086866831360507980) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793849541) (lf 639585917232857096) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946225) (lf 9076680879959936892964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828892453683332) (lf 9298239962830412316700) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 93091568025198314593337380) (lf 1157518571849728008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1125974681821265928) (lf 5839167571) (lf 5839167571)) (node (lf 69827377979451) (lf 8707755008982864412714) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102815008776331) (lf 9371765739143089799212) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094009373) (lf 1157562553523453978) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 9224443971639603740686) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 9002902928456405270596) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174537) (lf 9297996782744185028662) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468220762757857351) (lf 141302814277682) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642313) (lf 1126029657402867732) (lf 66528037642313) (lf 66528037642313)) (lf 3440955))) (node (node (node (lf 1188989886728896521) (lf 3506545) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 131403384971431) (lf 8855401038958056620110) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232104534087) (lf 693629114908885000) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023669) (lf 8781415882289246978086) (lf 2023669) (lf 2023669))) (node (node (lf 7600770206283894702214) (lf 8855211866882985787432) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819292327) (lf 1157516373229092878) (lf 12819292327) (lf 12819292327)) (node (lf 1098999269854716100) (lf 7305604285601620901902) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 17114816699) (lf 891820483057057842) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613844549658) (lf 9372026947921477763116) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228309039) (lf 1157552658589745188) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 891803990382395412) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 1126008766681727046) (lf 3440913) (lf 3440913))) (node (node (lf 128104447402121) (lf 9372062982216054931510) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 1157555959272161348) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255283307) (lf 891797393312727066) (lf 8255283307) (lf 8255283307)) (lf 3342661))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703087) (lf 9372026969911710318676) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717255) (lf 765686706799460360) (lf 131405532717255) (lf 131405532717255)) (node (lf 69827109511255) (lf 9002902911963730853926) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 417819) (lf 9371783751342576058408) (lf 417819) (lf 417819)) (node (lf 12416622761) (lf 90162369667092) (lf 12416622761) (lf 12416622761)) (node (lf 16577650887) (lf 9224119712466432475150) (lf 16577650887) (lf 16577650887)) (node (lf 139104664527037) (lf 1126008766681628722) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319057) (lf 9371864819434403758126) (lf 1319057) (lf 1319057)) (node (lf 466993) (lf 1157552658723962918) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 107756703334420) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 1071986461069115474) (lf 3490079) (lf 3490079))) (node (node (lf 1342130966965370923) (lf 8855419042361449857082) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 128106595147913) (lf 1157554860163170378) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 9002902905366661087258) (lf 68726792233005) (lf 68726792233005)) (lf 3391821))) (node (node (node (lf 13758603403) (lf 9150485859658302554128) (lf 13758603403) (lf 13758603403)) (node (lf 8855234388183685070992) (lf 9298276037806919712880) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 1107960283043086344) (lf 7583965261) (lf 7583965261)) (node (lf 66528440295481) (lf 93463991697450) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1253401) (lf 9371909852132142661672) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 141304022384660) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711885013) (lf 1107963581577969678) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 1099005860212703282) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 161631296618535) (lf 9371765743541136310324) (lf 161631296618535) (lf 161631296618535)) (node (lf 46734412161093) (lf 1157555957527330858) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 1098987168514752532) (lf 729121) (lf 729121)) (lf 3162411)) (node (node (lf 11879686315) (lf 9150512912042392404040) (lf 11879686315) (lf 11879686315)) (node (lf 1486246157188972619) (lf 1157559260223012968) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 69826438094895) (lf 765702102109732900) (lf 69826438094895) (lf 69826438094895)) (lf 3539291)))) (node (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (node (lf 61027123585067) (lf 9371900864724097204300) (lf 61027123585067) (lf 61027123585067)) (node (lf 14832738507) (lf 693629111150739464) (lf 14832738507) (lf 14832738507)) (node (lf 111225898279995991998988336) (lf 909817290185850916) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 43432789811215) (lf 9371765731446508404766) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 1157536164036034568) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1744981) (lf 9224443968341068857352) (lf 1744981) (lf 1744981)) (node (lf 69827243630683) (lf 8781559999676346351658) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 981886983818403978) (lf 9150485875051465343020) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107373) (lf 90168610930724) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 909811792090447892) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 1071964470836346948) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999369) (lf 9298077847537477845046) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211393167559) (lf 141303753916466) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098120) (lf 7231862351899992031258) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3375425))) (node (node (node (lf 92919001325703) (lf 3309941) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015105872015) (lf 8855419053356566134862) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534031) (lf 6272631650169745866760) (lf 52232104534031) (lf 52232104534031)) (node (lf 2007157) (lf 909818389160411174) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 8043564134837543878696) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 1157532865903755278) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 9002704740385986658318) (lf 1761367) (lf 1761367)) (node (lf 68727732084845) (lf 1062957271447273522) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12819095707) (lf 9150404811357684154414) (lf 12819095707) (lf 12819095707)) (node (lf 8523341871) (lf 1157560355171254308) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 1071947978161569812) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 1044946171204354122) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160329) (lf 9371846811632964010042) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 1157536168196784198) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 1062934181702942746) (lf 7449960523) (lf 7449960523)) (lf 3260743))) (node (node (node (lf 1269899) (lf 3391869) (lf 1269899) (lf 1269899)) (node (lf 7583703081) (lf 9298140915524447191126) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 8707628889501600137224) (lf 131405532717199) (lf 131405532717199)) (node (lf 1684415537923154006) (lf 9224281855247157641254) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 29139004497941) (lf 8043681228427855724584) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 10804936724) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 7453250295785603809294) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 1071967769371164722) (lf 2089087) (lf 2089087))) (node (node (lf 160532187643941) (lf 9150512897748741242926) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564849) (lf 1157555957258895398) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 127550328553492) (lf 8523603999) (lf 8523603999)) (node (lf 3227941) (lf 1126030756914511954) (lf 3227941) (lf 3227941))) (node (node (lf 102266259734699) (lf 9150666026733141884986) (lf 102266259734699) (lf 102266259734699)) (node (lf 8560262142083443769540) (lf 1157562556744679498) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788191944845393964) (lf 1062934181703204890) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3227987))) (node (node (node (lf 13758505093) (lf 9372080975723843518480) (lf 13758505093) (lf 13758505093)) (node (lf 3959873587) (lf 141296371245064) (lf 3959873587) (lf 3959873587)) (node (lf 7583965201) (lf 8781532959386884407304) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445145505848) (lf 1098971775351799850) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107194376) (lf 9371927866530652176424) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001528610971) (lf 141297579343898) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 8781532962685419290638) (lf 16711884953) (lf 16711884953)) (node (lf 1056895) (lf 1108015258624950322) (lf 1056895) (lf 1056895))) (node (node (lf 96218610196615) (lf 8043708256622689763380) (lf 96218610196615) (lf 96218610196615)) (node (lf 178126521466949) (lf 107762944606258) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105567) (lf 1044946171204288532) (lf 2105567) (lf 2105567)) (lf 3326251)) (node (node (lf 130303739125925) (lf 9371909869724328706120) (lf 130303739125925) (lf 130303739125925)) (node (lf 119860593516682) (lf 1157559260491448428) (lf 119860593516682) (lf 119860593516682)) (node (lf 13503584176538449985582) (lf 882795691481907236) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3440993))))) (node (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 12684992677) (lf 9150666034429723279432) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710789) (lf 1157560360137310318) (lf 59928551710789) (lf 59928551710789)) (node (lf 139654084812974) (lf 1062939679261081636) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 13758603397) (lf 9372080980121890029592) (lf 13758603397) (lf 13758603397)) (node (lf 64325524299827) (lf 141302814277665) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432137) (lf 8781559980984648679432) (lf 14027432137) (lf 14027432137)) (node (lf 136905641238745) (lf 8560172049193664806954) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6107160603) (lf 9372080988917983051816) (lf 6107160603) (lf 6107160603)) (node (lf 9224227824150619963546) (lf 88521021472794) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398212635) (lf 9224263827654508593166) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105597) (lf 1108019656671526962) (lf 2105597) (lf 2105597))) (node (node (lf 100067236438150) (lf 9371900851529957670964) (lf 100067236438150) (lf 100067236438150)) (node (lf 116561924391109) (lf 111059332055090) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 129749620506644) (lf 1777873) (lf 1777873)) (lf 3277107))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (node (lf 97318524510351) (lf 9150666036628746534988) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906480325) (lf 74772293779464) (lf 15906480325) (lf 15906480325)) (node (lf 132507192074417) (lf 1071946878650302500) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1216014783430770703) (lf 8855364983772758523934) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65424767508519) (lf 1157554855733985288) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 891790796242714638) (lf 64327135158293) (lf 64327135158293)) (node (lf 13946297033705294348346) (lf 1098971775352061994) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12684861595) (lf 8855364991469339918380) (lf 12684861595) (lf 12684861595)) (node (lf 16980091061) (lf 891802890870751265) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253801626) (lf 90163309215764) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 9224444001326417690692) (lf 3293449) (lf 3293449))) (node (node (lf 101716168335525) (lf 9371900852629469298742) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661167575174) (lf 1157536168062566468) (lf 117661167575174) (lf 117661167575174)) (node (lf 136904835670185) (lf 7231871359099246788634) (lf 136904835670185) (lf 136904835670185)) (lf 3522881))) (node (node (node (lf 92919001325701) (lf 3408249) (lf 92919001325701) (lf 92919001325701)) (node (lf 8781442908838841073806) (lf 9298239990318203011150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 747672308289945608) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675407239156768852) (lf 1125991174495420454) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 11879456911) (lf 9150404808059149271080) (lf 11879456911) (lf 11879456911)) (node (lf 8120639541) (lf 141296774299662) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907527) (lf 7305649321597894688782) (lf 65427317907527) (lf 65427317907527)) (node (lf 114852675792889672658419772) (lf 909835981346619442) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270367) (lf 9371783754641110941742) (lf 270367) (lf 270367)) (node (lf 17114325179) (lf 91262820859937) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 909820588183601172) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 8781713139655863271498) (lf 3375389) (lf 3375389))) (node (node (lf 8560118009301034123400) (lf 8855364999165921312826) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 1157554859894734918) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 882790194863439898) (lf 1941613) (lf 1941613)) (lf 3490121))) (node (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 9372062999808240975958) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 891787497708077064) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783927) (lf 1125991174495682598) (lf 17114783927) (lf 17114783927))) (node (node (lf 14429905049) (lf 9371864816135868874792) (lf 14429905049) (lf 14429905049)) (node (lf 32439015923739) (lf 141300800765972) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901657) (lf 891790796242960398) (lf 8120901657) (lf 8120901657)) (node (lf 69827243663423) (lf 129749620506674) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 98967590600869) (lf 9298140893534214635566) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105533) (lf 141298653085738) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 137447141163028) (lf 17114587351) (lf 17114587351)) (lf 3211559)) (node (node (lf 59926672416811) (lf 9372080998813587701818) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033081294923) (lf 130850541650002) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399170220) (lf 747687701452734500) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3490133)))) (node (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 9372062992111659581512) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1157562559697469558) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 882795692421578788) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555354756) (lf 9371864809538799108124) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 64325524299813) (lf 141304022384673) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 1071931485487513608) (lf 14027399313) (lf 14027399313)) (node (lf 2056315) (lf 9224254835848416624682) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 9371729710346070769708) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074925) (lf 1157555956453589018) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 1071934784022396942) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 8560181070686570725444) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 9372026952319524274228) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924366468) (lf 17247649842) (lf 116561924366468) (lf 116561924366468)) (node (lf 9445732885817342951584) (lf 137447141425172) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403519221903) (lf 9372062994310682837068) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139655) (lf 693629112761401352) (lf 44535523139655) (lf 44535523139655)) (node (lf 9445818464107209818288) (lf 7231889380094826070054) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 113811198697607) (lf 9298239963929923944478) (lf 113811198697607) (lf 113811198697607)) (node (lf 11437512784544570728486) (lf 1157562552315494408) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 102762974726248130400518164) (lf 1098956382188765198) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980599003) (lf 9076861027243566923818) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 9298140892434703007788) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 90165456699425) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 765703198936973332) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 1071965570347974726) (lf 3326223) (lf 3326223))) (node (node (lf 128104984289447) (lf 9298140897932261146678) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964805) (lf 141300398178372) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355079848104) (lf 765696602404110362) (lf 136355079848104) (lf 136355079848104)) (lf 3227973))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719405) (lf 9298140914424935563348) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 8707610875103090622472) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443416757) (lf 8781532975879558823974) (lf 16443416757) (lf 16443416757))) (node (node (lf 221205) (lf 8855274917277769089064) (lf 221205) (lf 221205)) (node (lf 12416639145) (lf 1157559254183215118) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 747675606824828942) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245805) (lf 1071965570347876402) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319071) (lf 9371846805035894243374) (lf 1319071) (lf 1319071)) (node (lf 12819226783) (lf 1157533967026012198) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 1098971775351734292) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 1071984262045827154) (lf 3359007) (lf 3359007))) (node (node (lf 10994736881380318609451) (lf 8043744288718243676218) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 128107132035271) (lf 1157562556476244038) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930637) (lf 891797394118197274) (lf 68727060930637) (lf 68727060930637)) (lf 3244363))) (node (node (node (lf 11611021451) (lf 8855193839290336739344) (lf 11611021451) (lf 11611021451)) (node (lf 11879653521) (lf 9298276025712291807322) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 1062924286098292744) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 882798990016790570) (lf 2039929) (lf 2039929))) (node (node (lf 117658348617862) (lf 9371873823335123632168) (lf 117658348617862) (lf 117658348617862)) (node (lf 94905178124558541550665754) (lf 141303082745876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 1062927584633176078) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 137447141425202) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368103) (lf 9298276001523035996206) (lf 1368103) (lf 1368103)) (node (lf 2105505) (lf 141298653347882) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 108857154650132) (lf 778333) (lf 778333)) (lf 3457321)) (node (node (lf 11068532865974057410602) (lf 9298077857433082495048) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1486237360290627659) (lf 141304022384722) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826572574799) (lf 765702099962249252) (lf 69826572574799) (lf 69826572574799)) (lf 3211609)))) (node (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 34637770743847) (lf 9371873843126332932172) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871749) (lf 639585919380340744) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695761) (lf 891802891676336164) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828892453732484) (lf 9372026939125384740892) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 93091568025198314593337364) (lf 141296371384328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 8781713103371979554824) (lf 6107603027) (lf 6107603027)) (node (lf 68727732002907) (lf 8781541985277836836906) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 120409073901723) (lf 8855274919476792344620) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107757) (lf 1157516374705487908) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 747682203089190932) (lf 138003542139083) (lf 138003542139083)) (node (lf 3416479) (lf 909834882371895364) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241161) (lf 8855337975369133785142) (lf 57727112241161) (lf 57727112241161)) (node (lf 179225630408775) (lf 141303082745906) (lf 179225630408775) (lf 179225630408775)) (node (lf 66528037642281) (lf 1126030756914511892) (lf 66528037642281) (lf 66528037642281)) (lf 3506491))) (node (node (node (lf 1188989886728962057) (lf 3539313) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 105015105904783) (lf 9150548944137946316878) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197556295) (lf 8559982879317617229832) (lf 61028197556295) (lf 61028197556295)) (node (lf 2056437) (lf 9224137740059081523238) (lf 2056437) (lf 2056437))) (node (node (lf 7600842263877932630150) (lf 7379481348182792060968) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802505322663) (lf 1157518572252381198) (lf 135802505322663) (lf 135802505322663)) (node (lf 120960776315076) (lf 693632413443768334) (lf 120960776315076) (lf 120960776315076)) (node (lf 16846119099) (lf 909834881834975282) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614550798350) (lf 9298276000423524368428) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 1157554857613033508) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 909818389160312852) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 8781713137456840015942) (lf 3457297) (lf 3457297))) (node (node (lf 97318121808009) (lf 9372080996614564446262) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 1157559257807093828) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 909811792090644506) (lf 7315742795) (lf 7315742795)) (lf 3162439))) (node (node (node (lf 7379454313395251101828) (lf 3244411) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288702993) (lf 9298276022413756923988) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 7305676339897124077576) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511223) (lf 909818389697478694) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 679963) (lf 7527172394363048755240) (lf 679963) (lf 679963)) (node (lf 12416524441) (lf 141298250317844) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101254) (lf 765690005334343694) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139104127525053) (lf 111056177938482) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 7896134300734210031662) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 1157554857747251238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 108856349179924) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 1099008059235991634) (lf 3522847) (lf 3522847))) (node (node (lf 102816082665643) (lf 9150566947541339553850) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035269) (lf 1157555959674814538) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788193594314408012) (lf 9076689881661633511450) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3490125))) (node (node (node (lf 13758734475) (lf 9371864802941729341456) (lf 13758734475) (lf 13758734475)) (node (lf 32439284441139) (lf 9372063014101892137072) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 1125974681821003784) (lf 5436448785) (lf 5436448785)) (node (lf 66528306077785) (lf 1044928579018047530) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945329673) (lf 8855419032465845207080) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393243) (lf 1157515274522755098) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368537) (lf 1125977980355887118) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099197104318) (lf 1126027458379579442) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 161631833489447) (lf 7527172400960118521908) (lf 161631833489447) (lf 161631833489447)) (node (lf 1459212463857270853) (lf 1157559256062263338) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 1107994367903711252) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195179)) (node (node (lf 130304007577771) (lf 9371873840927309676616) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416455883) (lf 1157560359734657128) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584177088541573198) (lf 8560054952304818077732) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3318163)))) (node (node (node (node (lf 1171591) (lf 3244397) (lf 1171591) (lf 1171591)) (node (lf 61026049810447) (lf 9298122895628379537484) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906480331) (lf 747672307484491784) (lf 15906480331) (lf 15906480331)) (node (lf 111225898279995991730552880) (lf 8781559996377811468324) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 43433863553039) (lf 8043618172535514284062) (lf 43433863553039) (lf 43433863553039)) (node (lf 134153036562613) (lf 74772293885960) (lf 134153036562613) (lf 134153036562613)) (node (lf 48933972369477) (lf 693632409685622798) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827243630651) (lf 9224281857446180896810) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 981886983952621706) (lf 8043699245025388494892) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107357) (lf 141298250432548) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 84667898478612) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 1098986069003223108) (lf 3547567) (lf 3547567))) (node (node (lf 89462576903014139050622984) (lf 9371864823832450269238) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 113812943986823) (lf 141304022384690) (lf 113812943986823) (lf 113812943986823)) (node (lf 1621361844068098088) (lf 7305649328194964455450) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3408193))) (node (node (node (lf 110512261111943) (lf 3342709) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458746023) (lf 9150566958536455831630) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 738665109035188232) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867093) (lf 91264968441894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035244966473436872712) (lf 8855220874082240544808) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 3825655849) (lf 1157533965415399438) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254355) (lf 6125057700878335901710) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732019293) (lf 1071964470836232242) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14966579355) (lf 7600896323561772761134) (lf 14966579355) (lf 14966579355)) (node (lf 8523341855) (lf 1125990077601628196) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 1125991174495322132) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 1062960569982271562) (lf 3424537) (lf 3424537))) (node (node (lf 6789194545579406164104) (lf 8043699252721969889338) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874249) (lf 108857154650145) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 1071941381091901466) (lf 7449960491) (lf 7449960491)) (lf 3293511))) (node (node (node (lf 1400971) (lf 3416479) (lf 1400971) (lf 1400971)) (node (lf 7583703057) (lf 9371927891819419615318) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491847) (lf 8781415865796572561416) (lf 131406606491847) (lf 131406606491847)) (node (lf 1684415537923153974) (lf 1044926379995054118) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 46731190542357) (lf 9298059825442386935848) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 8657453076) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385289) (lf 765690007481827342) (lf 5973385289) (lf 5973385289)) (node (lf 69827243729007) (lf 1098989367538040882) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 160532187676709) (lf 9298086850338686091310) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105535) (lf 1157559255793827878) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 129749620244500) (lf 14967070935) (lf 14967070935)) (node (lf 3260709) (lf 1126034055449444434) (lf 3260709) (lf 3260709))) (node (node (lf 95669055742090) (lf 9298239979323086733370) (lf 95669055742090) (lf 95669055742090)) (node (lf 7969930299079227113608) (lf 141302814277714) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 138554573168844) (lf 1071941381092163610) (lf 138554573168844) (lf 138554573168844)) (lf 3277139))) (node (node (node (lf 11611119761) (lf 9371765728147973521432) (lf 11611119761) (lf 11611119761)) (node (lf 1378133375436881971) (lf 141298653020193) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448525) (lf 891787498513547272) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955257345633878072) (lf 1107978974740758570) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14563877001) (lf 9298239969427482083368) (lf 14563877001) (lf 14563877001)) (node (lf 138001260044443) (lf 882790193923629082) (lf 138001260044443) (lf 138001260044443)) (node (lf 9150562459341049888920) (lf 9002893891570336563214) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056893) (lf 1126029657402867762) (lf 1056893) (lf 1056893))) (node (node (lf 100617059360903) (lf 8855364995867386429492) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 141300398063666) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826977) (lf 1062960569982205972) (lf 1826977) (lf 1826977)) (lf 3375405)) (node (node (lf 12684992683) (lf 8855419050058031251528) (lf 12684992683) (lf 12684992683)) (node (lf 1679437) (lf 1157560360003092588) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 891802890870865956) (lf 140203907735759) (lf 140203907735759)) (lf 3473761))))) (node (node (node (node (node (lf 9262121092) (lf 3195235) (lf 9262121092) (lf 9262121092)) (node (lf 15906218149) (lf 9298239987019668127816) (lf 15906218149) (lf 15906218149)) (node (lf 59929625469003) (lf 1157562559160598638) (lf 59929625469003) (lf 59929625469003)) (node (lf 131957436039342) (lf 1071946878650040356) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 13758734469) (lf 9371765730346996776988) (lf 13758734469) (lf 13758734469)) (node (lf 29140480991253) (lf 141303082745889) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 9224281838754483224584) (lf 16174948557) (lf 16174948557)) (node (lf 136905641238713) (lf 8707746001783609655338) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 50031738740763) (lf 7600842279266732589100) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 141297579606042) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905995) (lf 9224281842053018107918) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 1126034055449444402) (lf 2105593) (lf 2105593))) (node (node (lf 1384489) (lf 8855419039062914973748) (lf 1384489) (lf 1384489)) (node (lf 954875284611965060) (lf 141300800766002) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105561) (lf 130849266352148) (lf 2105561) (lf 2105561)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3342703) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221931) (lf 9298239989218691383372) (lf 131403519221931) (lf 131403519221931)) (node (lf 15906611405) (lf 1098953083653881864) (lf 15906611405) (lf 15906611405)) (node (lf 132507057856721) (lf 1098968476817178660) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96216999387271) (lf 9371873817837565493278) (lf 96216999387271) (lf 96216999387271)) (node (lf 34638307680295) (lf 1157555955245629448) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327672045637) (lf 78070828662798) (lf 64327672045637) (lf 64327672045637)) (node (lf 13946306040904549089338) (lf 1107978974741020714) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 14832345243) (lf 9298086849239174463532) (lf 14832345243) (lf 14832345243)) (node (lf 12684992669) (lf 891802894830452772) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967399051418) (lf 891802890870751252) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3326217) (lf 9224281872839343685702) (lf 3326217) (lf 3326217))) (node (node (lf 92919941079177) (lf 8855401025763917086774) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661570228358) (lf 107757643005985) (lf 117661570228358) (lf 117661570228358)) (node (lf 136355549880520) (lf 747682206042079258) (lf 136355549880520) (lf 136355549880520)) (lf 3547567))) (node (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781505959783715651726) (lf 9372026966613175435342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300615) (lf 7231871349203642138632) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407239156768820) (lf 7305793449980110340134) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14026940559) (lf 9371765736944066543656) (lf 14026940559) (lf 14026940559)) (node (lf 8120639529) (lf 1157552657113350158) (lf 8120639529) (lf 8120639529)) (node (lf 12617996333166656897094) (lf 738668409717555214) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 114852675792889672658288700) (lf 108857154650162) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270365) (lf 7600959373956556062766) (lf 270365) (lf 270365)) (node (lf 12819292335) (lf 141298384650278) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 93463991631892) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 9224434997425697816650) (lf 3391773) (lf 3391773))) (node (node (lf 8560118009301034107016) (lf 9298086856935755857978) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502125765) (lf 1157555959406379078) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792478797) (lf 8560172040397571784730) (lf 68726792478797) (lf 68726792478797)) (lf 3539273))) (node (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 11879686313) (lf 9372081014206750490710) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297806) (lf 909801896485994504) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577650871) (lf 9224416963235979001894) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429708423) (lf 7896134297435675148328) (lf 14429708423) (lf 14429708423)) (node (lf 67623924949035) (lf 10805198868) (lf 67623924949035) (lf 67623924949035)) (node (lf 103972048106303450790821912) (lf 909805195020877838) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 69826975227999) (lf 130849266352178) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 94569275629700) (lf 9150666020136072118318) (lf 94569275629700) (lf 94569275629700)) (node (lf 1515697) (lf 1157532867782803498) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 107757643005972) (lf 17114587343) (lf 17114587343)) (lf 3227943)) (node (node (lf 59926403964965) (lf 7600977402648716738632) (lf 59926403964965) (lf 59926403964965)) (node (lf 58829174317131) (lf 141303216980050) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 7231871364596804927524) (lf 1957999) (lf 1957999)) (lf 3539285)))) (node (node (node (node (lf 1351813) (lf 3342691) (lf 1351813) (lf 1351813)) (node (lf 26941189349415) (lf 9372081006510169096264) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323595) (lf 639585915219591176) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946281) (lf 8560172045895129923620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828891648376964) (lf 8855419025868775440412) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 64324987297813) (lf 141296371138568) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 1098953083654389768) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979499) (lf 7453376411968333201450) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 102814874558603) (lf 8855247897879028072492) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094074909) (lf 1098962979258638362) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 1098956382189273102) (lf 67626072694811) (lf 67626072694811)) (node (lf 3252619) (lf 8707755023276515573828) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241189) (lf 9372080995515052818484) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 127550328553505) (lf 1630279) (lf 1630279)) (node (lf 2900074) (lf 1099005860212703252) (lf 2900074) (lf 2900074)) (lf 3359035))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015105904807) (lf 9372081008709192351820) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523139599) (lf 7231817306008113594376) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464106941382832) (lf 765703201621360678) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 113811198828687) (lf 9372026940224896368670) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639143) (lf 141296773791758) (lf 12416639143) (lf 12416639143)) (node (lf 134704738771141) (lf 693632411296284686) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980598971) (lf 9224434979833511772202) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882915343) (lf 9371927868729675431980) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 90168611192868) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 91262820859924) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 1098987168514850886) (lf 3375377) (lf 3375377))) (node (node (lf 101716168335497) (lf 9150666024534118629430) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 1157552660737228868) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621220008) (lf 765696604551594010) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3260741))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719401) (lf 9150666041026793046100) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 8781397851398063046664) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135043461982617780) (lf 891803991187963942) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 417813) (lf 9150422822457658785832) (lf 417813) (lf 417813)) (node (lf 12416639129) (lf 1157560353694859278) (lf 12416639129) (lf 12416639129)) (node (lf 14967038151) (lf 7231871352502177021966) (lf 14967038151) (lf 14967038151)) (node (lf 139105067180253) (lf 1098987168514752562) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319069) (lf 8043699246124900122670) (lf 1319069) (lf 1319069)) (node (lf 17114325167) (lf 1157536166049300518) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 1107978974740693012) (lf 6376087631) (lf 6376087631)) (node (lf 3408159) (lf 1099005860212703314) (lf 3408159) (lf 3408159))) (node (node (lf 1342130966160048171) (lf 9298122885732774887482) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 128107668906183) (lf 141300800831562) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930605) (lf 8560181047596826542106) (lf 68727060930605) (lf 68727060930605)) (lf 3293515))) (node (node (node (lf 13758505099) (lf 9371765723749927010320) (lf 13758505099) (lf 13758505099)) (node (lf 16174686377) (lf 9372063002007264231514) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 1071931485487251464) (lf 5436465169) (lf 5436465169)) (node (lf 66528440393833) (lf 891806189405749290) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117659959230598) (lf 8855401018067335692328) (lf 117659959230598) (lf 117659959230598)) (node (lf 94905178124558541550600218) (lf 141303216979988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 1071934784022134798) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 1062977062656868402) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 30239724216359) (lf 9372062977818008420398) (lf 30239724216359) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 1157552658992398378) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 1062958370958917652) (lf 761937) (lf 761937)) (lf 3506473)) (node (node (lf 11068532865974057410596) (lf 9371864833728054919240) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1486246156383649867) (lf 1157554862176436328) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 69826572574767) (lf 7231889378995314442276) (lf 69826572574767) (lf 69826572574767)) (lf 3359067)))) (node (node (node (node (lf 1122439) (lf 3309929) (lf 1122439) (lf 1122439)) (node (lf 25841409253391) (lf 9150539935839179931724) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980293) (lf 8781289765007005958152) (lf 13758980293) (lf 13758980293)) (node (lf 62129722695729) (lf 8560181053094384680996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 9372080982320913285148) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 1157532865501102088) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107619411) (lf 9224434961141814099976) (lf 6107619411) (lf 6107619411)) (node (lf 68727732002875) (lf 9224263843047671382058) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 837756402579759242) (lf 9371783753541599313964) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107741) (lf 1157518573728776228) (lf 8389107741) (lf 8389107741)) (node (lf 121510733373595) (lf 84665750994964) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 1044942872669470788) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128485) (lf 9150485880549023481910) (lf 57727649128485) (lf 57727649128485)) (node (lf 179226167279687) (lf 141303216980018) (lf 179226167279687) (lf 179226167279687)) (node (lf 62129453998121) (lf 6125057707475405668378) (lf 62129453998121) (lf 62129453998121)) (lf 3522875))) (node (node (node (lf 92918464454791) (lf 3178869) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458746027) (lf 9298122896727891165262) (lf 131404458746027) (lf 131404458746027)) (node (lf 43435743043599) (lf 8781343808202534502408) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056439) (lf 882796790993535014) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574581174406) (lf 7600842277067709333544) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16577388711) (lf 141296774037518) (lf 16577388711) (lf 16577388711)) (node (lf 134155184308437) (lf 8559982882616152113166) (lf 134155184308437) (lf 134155184308437)) (node (lf 1144052860663316666) (lf 107757643006002) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10551960982613844549646) (lf 9372080991117006307372) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341879) (lf 1157555957124677668) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 91264968343572) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 9003083073541012045894) (lf 3490065) (lf 3490065))) (node (node (lf 101716168319113) (lf 8043681238323460374586) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 1157560357318737988) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 84667898675226) (lf 7315742763) (lf 7315742763)) (lf 3211591))) (node (node (node (lf 7379454317793297612932) (lf 3277179) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583703085) (lf 9372081013107238862932) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491851) (lf 765686708946944008) (lf 131406606491851) (lf 131406606491851)) (node (lf 66528440148023) (lf 8707773021182350671910) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 679987) (lf 7600959370658021179432) (lf 679987) (lf 679987)) (node (lf 16711622825) (lf 141298384551956) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 7231889366900686536718) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 1044946171204288562) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1315079681447624741) (lf 8043708253324154880046) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564861) (lf 1071947978161569825) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 111055640870932) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 1126029657402867794) (lf 3178789) (lf 3178789))) (node (node (lf 96218878664843) (lf 9298140900131284402234) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107668906181) (lf 1157559258209747018) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788193594314407980) (lf 909811792627712026) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3359055))) (node (node (node (lf 10537279621) (lf 9371873810140984098832) (lf 10537279621) (lf 10537279621)) (node (lf 3691421747) (lf 9372081028500401651824) (lf 3691421747) (lf 3691421747)) (node (lf 7583965257) (lf 882780299258789896) (lf 7583965257) (lf 7583965257)) (node (lf 66528306077753) (lf 1062942977795964970) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573028833030774804) (lf 9150566937645734903848) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 105015911211163) (lf 1157516374034399258) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 7305793436785970806798) (lf 16711885001) (lf 16711885001)) (node (lf 9445881518900173848766) (lf 1071986461069115442) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 161631833538599) (lf 7822338320538517733428) (lf 161631833538599) (lf 161631833538599)) (node (lf 178125984563269) (lf 1157560355573907498) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 1126008766681628692) (lf 1827037) (lf 1827037)) (lf 3244331)) (node (node (lf 103915460059301) (lf 8855401035659521736776) (lf 103915460059301) (lf 103915460059301)) (node (lf 113263389532298) (lf 1157562558757945448) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503584177088541573166) (lf 8707628904894762926116) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3375457)))) (node (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 8855419052257054507084) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432133) (lf 765686706262409224) (lf 14027432133) (lf 14027432133)) (node (lf 111225898279994892218925104) (lf 9224281854147646013476) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 43433863667727) (lf 9297996769550045495326) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 74775448403976) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51132995625029) (lf 747675606019375118) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827243499579) (lf 1044928579018309674) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280084) (lf 9150503889449974857772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 882795691481792545) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356763) (lf 1044919782924828692) (lf 138003676356763) (lf 138003676356763)) (node (lf 3383707) (lf 1107993268392181828) (lf 3383707) (lf 3383707))) (node (node (lf 89464347826477860678582280) (lf 7896134305132256542774) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118210990497927) (lf 891820483057057825) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621357445551554600) (lf 738675006787321882) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3440961))) (node (node (node (lf 84122371432581) (lf 3211639) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384938639) (lf 9298140911126400680014) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330887) (lf 7231862342004387381256) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727597867061) (lf 1044926379994791974) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389090458612408334) (lf 9150368779262130241576) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639543) (lf 1157536164438687758) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254343) (lf 6272631653468280750094) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727732019261) (lf 1098986069003108402) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122606218076303) (lf 8043618181331607306286) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325111) (lf 1157562554194542628) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 93461844148244) (lf 16980353243) (lf 16980353243)) (node (lf 3473689) (lf 1071967769371230282) (lf 3473689) (lf 3473689))) (node (node (lf 8560118009301034123428) (lf 9298077849736501100602) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135164195684672269221896) (lf 108860308865094) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8255266891) (lf 1098962979258777626) (lf 8255266891) (lf 8255266891)) (lf 3342663))) (node (node (node (lf 1663115) (lf 3441021) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 9150666042126304673878) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 9002776794681489833992) (lf 122609439662223) (lf 122609439662223)) (node (lf 1684412239320891446) (lf 1062940778772971558) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46732801155093) (lf 9371846801737359360040) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115755) (lf 17247387668) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 8781415869095107444750) (lf 8120901717) (lf 8120901717)) (node (lf 69827243728991) (lf 1107996566926999602) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 99517413531813) (lf 9371873826633658515502) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 1157560355305472038) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 130849266090004) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 9224444023316650246252) (lf 3309861) (lf 3309861))) (node (node (lf 102266125508746) (lf 9372026955618059157562) (lf 102266125508746) (lf 102266125508746)) (node (lf 8560262142083443769480) (lf 141303082745938) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 138554573168812) (lf 1098962979259039770) (lf 138554573168812) (lf 138554573168812)) (lf 3293523))) (node (node (node (lf 13758603409) (lf 9371864807339775852568) (lf 13758603409) (lf 13758603409)) (node (lf 1482805) (lf 141300398063649) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 8781541966586139164680) (lf 14027448521) (lf 14027448521)) (node (lf 136905775554793) (lf 1125993373518676010) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14564139161) (lf 9372026945722454507560) (lf 14564139161) (lf 14564139161)) (node (lf 855787295844155546) (lf 882790198017556506) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794139) (lf 9224254820455253835790) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 1099009158747635762) (lf 1056889) (lf 1056889))) (node (node (lf 100067236446375) (lf 8855392017465150701620) (lf 100067236446375) (lf 100067236446375)) (node (lf 112713432342661) (lf 108856349179937) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810649) (lf 1071967769371164692) (lf 1810649) (lf 1810649)) (lf 3391789)) (node (node (lf 130304812884139) (lf 9150566955237920948296) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388921925) (lf 1157562559026380908) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191861423) (lf 909817289648783396) (lf 132507191861423) (lf 132507191861423)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p33033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec25c46198e061c244d886f90b1615ec30f861908da11ec2f389a310de030c23450b184b60974463804d10dd42be2c3836d06d20402856d0830e061c244d88705136a0df44ce85cd154a0f645f750ab82061c0c38389b30e1226c438289b50df2161c2c1836d06ca12e4095863b110e19f484e88470b9e173438b8913133a1ccc040886f04ba42a623d80c0a1071c0c38389b30e121c142c385830bba420c26f84e3134a26641be84b4a14f14445e750a58e7603da851c25d08f6187a841c7090e0a17742ef8703213e420c850c089110d420e84185c50e061c1c4d9870913621c144da86f90b0e0db41b48539062e1b2c84e885b06a60b1c1648715118e21f441581010c3e013c23b8998a13f1c0c38389b30e0a26d42c385830c7618f425b89a4a13b0c5c29c867d0d96211484dc85d10b542667b981d0a12f0204437802b212b040443e470b8b1e2014385875702b9424e3b0815ca123404c0ba508f8ebe42363fa87b0a117169c5f950878c7e41be5cc906f1671420e38487052106177c2ee8425210d217e424885ea10f1c0c38489b10e0e26cc2ca88c706d20d94843815f053d422638e8742a10f1c0c38389b30e0a26d44b9863f17d2161c2c184b3176a2694842c4a315e1420e38487050bbe42142c38583096a1c0c38389b30e1226c42ca88c70e0a0da41b29082a10b1c2438285dd0bbe1c0c4d887071366164c4cc8595118e0da41b2837d2107193c840c15f053141fe01e8047000d41f65e8850b17b941ee0308f8ea0f32e4c5b782e717ed1ea62c787a920ef214440250758e121c142ef50738b0e0db41b48017020141c60338006a0df0a1c578506d979a10d4603506b80c20472834c1390231419e38487030c05419602d8006a0c7413c58550058b16161c008800907c11c8642887208ed71dac8028396a0c30dac1ae80270042090282fc36b06ba008c00e8240a0bb00941d3505b80c2001a82cc28f02b9415e57780cf172d415638487050bb9044e1a181130285414e133815f037940de2bd8703206d41461ae857b0285043e0878006a09f016c047504d829e0c7419f836ea09713c425b503b88fe157c822903b0b1a0fd4824c4f1071918c6384848b0c6115f62bd857d06dd411e3848630a08b14ec29e838ca0870fd423250418f3a0d527b8c58f1ee2073a81fc60f0bf140ee23f903b0b190816102836ea06740cc1aa503d82be071a81dc3c708c940e61ce8006a06f1814234408b80b6022a81ac71d10051ffe2ba874710ba1fe23eac71b0ffe15d2205c31508151e0e2bc8464881714d42e981ef08161e0c40087d4a0671e6c431c86510c540c60e2802707bd2cf659e8b3f06dd40be09182970e921e26424878896c72d945b1836e96832d045a1836ea05b009c003502b8b8616d46a44fab87de3eac0e84fcf8b1e3f3c0b95029814a1cac3dc5027814a1d9c395c8410e551e3e432878ea04b21743a350238e0218741aa882f10621e82810c6fd0e02175a80fc85d10554076420885493cb15d43f788650fed1fa643287e88faf21943eb481b90a2206a467c7090e0a1c0c52585ef14892336382890b12a1232610c821f15691a8600b869b8012001a347c7050e061a3c34b869d0d4229c234ac7090e0e233c464859311991a3e38287030d1e276434a89e48d1f1a6c34789d69ffb3ff41ca501b8fea1ef280cc20d03a5405e10b81d2a02b05cc0ad90139f861d8a7fcc0591f8d1dee38487071ff11c4e389877aa0231dec1bb87130f65403e1f98fab03a540367cd8394a01705dc804c7130ed5401e3b58399200b1c4c3df472990a61ca2801cb9b01a62c42800c187032a063c5558b3b0016059a7fbc4371fed3ffe38487070b4e16a41d48187072a05cc7fec7bd0fea1da27fdc3a9075e0ed45db8aab001a0e224d7c7090e0e165c2cc89ae9ff3165c2cc8a5e9fef16d47d7cfaf0b1d1f3642087cc9feb2c1c7f9c0d317193fc606b8fde9fdf16c42c747618e261d827f6cf671fbe2e327f5c7090e0a3f327f4c011082e0e327f3c7090e0a0dac1b2805f0022105c2ee820b01253f960ae8fe39f861dca7f0c0d516193f7e06a8afa9fb31c243828fd89fbb005c00347df8fea1f7a7edc58f10161f7641187dc9fb307ec2ef4fd78792169a7eac219039d3f4e0b88fd18b1e3f3e3b28853100d3f3620a85dc9ecf035c7b34fcb843e05da7e4cc05086a2f2a7e3c011000d3f1606f8af09f8721443ab4fc1961a034c5cb4fbf8b6a3ef67d283f09f773dbc3e6478590461e127dcc03901953ede06180151f6b016405a4fb38cb225ba7d8c65714913ebe4068f919f520fca485c7090e0a3e444854fad880a0fc47cccf9906ed3eae3bc8fa98fea1f3a7d3c40507e13e963e7858f0e2220327d1c0591f4300840034f9f87e63e761cc8f9b9efe1f2a7ccc7c91f2f21443d44f9580b23e4e06180b49f231c2438285d10ba625a2485c90b0b9a2422386c7750e1a1d940b94f8f803a001a7c6c0591f1700540034f8980b2001a7c3c40506f53e160f3815c9f07163c1cc8f81900e3dfe42987b69efb163c7b881d29ef721043bb470f8e1e3de6404858e9eef29042f78a3a9eeb17442e98a6a9ee7163c7b8c7771edf21044044f6d8eea3dae42987649ed31c2438182330c093d9e0698b069ecb16c42de8b709ec72f9c10c8b509ec311dc12d85970c39) (ReplayFast.packedGroup 6 0x21d4065805900fa22340498539062e057c4bc82c50262036c4d94131828e40ba03ec58b06d60db4065809702aa41543818705145e1c2451486f90b060d9403e892104ae173c18a8a8703de1df43c0871f0e321d34430812b0d96040c2b681310272228a149c00f0b060db41b280bb0526057c04a808f00b604aa149c7030b0e0db41b48979136604363838703145a0b143828a2f06221c24514825d029602ec00781550df2160c1b6836509ca0a5c06d888d0256016c04781f921921c543c3885b052604341aa879f0e2e211c852410d8e061c1451786f912a6228c085810d1382288c171852f0d8d254e381832f067227044a9905f021d43263838703145a0b1437c8845214b19f42c89031000d0a5e3838703145a13941628705145e0c440a58155052e1e1c38a90a4a063162c2c3836b06d200f481850c7804e0712862c70721871c242d450c181ae2d4285fc7090e0e06a42d450bb96aa42be15c90ab855200ea850c0d71725427e5c980d3161142565c980cf15d53eee2c78fbb07dd420e00f800695330ddc8478158952f1c1c3818a2d0e0a28bc1b483650c7618fc3a3c29f12f11cee3a3885d0e7528564a9809d142926d638c882e9367040443f49b1803e032a4d1c68d0e061c1451785830af60d941ae83050a52270434c8a22933b0024003899902be01b402a499986d60d9402e820a92e71c2438385a9009e169a489c7090e0e2fcc59c81b90b5d231e54c8a97075e2a8a443c67d0786212c3e1c8310f8521f601b800690df004c1cfc00d038d04be1b58369037e07140058f8a80771c0c38489b1073e266423b87071366164c38289b50076244c2e786f904ae187c41587150efe221c8418bfb0c7e25cc18a836906ca07bc0aa829e80771c0c443870913621c1c4d9839f1332164c8418705136a0da41b2812f0c7e25cc01d899d0b9a2fbc14f87090e0e057c2d7403b8e061c1c4d9803b10fa0b240a4839f1332138c38489b1118e0204437825d2156268a097c703007621f444387091362420c38289b517f617344ce812f118f1c0c01d887d073e2664016808110dd00ee381870913621c144da88872106427c5fd85cd133a231c01d85870b0612e483980112175231e443803b0e061c244d8870713660e7c4cc859321061c144da85870b060db41b483651226173c5f78bfb0c7e25cc25c829f020200340dc8166910f231c3838709073e169a097c7030e1226c438389b3073e26642c984e308ee1be4164867d108e1c5c09781490e66221c03e886f04ba0302097c7030e1226c438389b3073e26642c984e30e0a26d437c909d025e17344378081133926968398006918f1c0c38489b10e0a26d4841870713660e7c4cc859317de17344ce85cf122618ec271858706da0da4040808900ea21bc443812f059221f4350810080770e7c01d84df80220e2a01dc703134a0e7c84b85830b16420c3818705136a1c244d8839f133242544ce842900be1c1c4d9859306d60da45f785cf12260204043808910de221c26f82c705920b14463887d12e6057c0e3803b000d425e38487070b4d42562e6837317610e7e84187030e1226c438289b5073e26742e6889a93571c1c382836906ca193c1c68013053118667fc80ca873f1c0c38489b1073e231c30c80290e0a26d42c3836d06d226ac2e79097122540b60128006873f0e7c4d5d08311372f7c3f0c0d717290e7e30c802921061c0c38389b30e1226c438289b50b16161c2c183690b9e4254489808110de1f8421483e107ba017c04380890b22221c1cf812f0c7e25cc8169052873f1c0c38389b309b626ac1cf8006825f1c1438189b5062e14e438489b108f609740a5870713661be41b6812e89bf1c1438189b5062e14e438489b108f609740a5870713661be41b6863d09be04be33e8845108e1c5438b87470e661fec09080bf0aea040c097809720a2226a3f0c7030e1226c438289b50b9e244c84a861900521c1c4d986f90b0e0db41b4837106fa269431e84df0a6642bc2c8867d108a1c543f084ad020221f406e90a0a15f1c1438189b506fe1c244d886190052173c489858b0b0e0dac1b483df038a009c85d4619a1061c0c38389b30e1226c438289b50b16161c1b583690c3216442ca88c7215e2a941f081c70b9e1734489899d02be0df44b9864f0c7e2aa2859c4e5216311ec85650af8e061c244d88707136618642ca88c7009a21bc027887d216642c485750bd80d2001a857c7030e1226c423d8707136613940a490ad818242ae399871721531cf407c4619a1061c0c38389b30e1226c438289b50b16160c30c85cf0b9a244c4ce9095215242b4214805f0102022443788870296097429c831713461cc438a8747024242ac272887d0d4242ba84ac7030e0e26cc2c3836d06d20b248599094a17701d400350a98e061c1c4d989a509be1c144da863d0e1226c430c85cd133a173c48986f90cfa211c38b8733010221bc12e89a3810221bc0a590a88c33420c381870713661c244d88705136a1be45528bef07a642c430c882d0e2e211c85989a3134a18f426f867c93471c0c38389b321062a948598bef07a60f645d88bc50752126c4d184db21730e5c85bc379216b3e5c3da50b3858e0b24463804f10f9268e8418aa517de0f4c1ec87030e1226c48588619105a1c5c423870713661be42c385830cfa)) (q (ReplayFast.packedGroup 6 0x220c16481490df20d941ae817912d60ce412683550f3a1c543bf81eb0392072c4ef906505fd28262c5836d06d602ac06547198e061c2484e888306d20d9400780110e32225614c82968e331c14381870914ee1c1c53a85870b060da41b287188fcb1f9405e87090e061c1453b870714ea0da41b28007001e004414c898d0c7e0a5c837473b9f162f2229cc8950a72036c091873b01ed1f961b6805914511cd605e908f0e124274383836b06d2003c00481bd0d8a16a4802471989720a7c5298a7b131910fe38487030c0902f605e801d0b160db41b58017019502f600b80bc84a31c24381858b206e182205ec0bd0e061c2443c858b06d60da4012843f141211e400e9097038a21d40bd903704a110fe00e8709017a00942c3858b07ba0014000857b06d60da41ae90a504a2119481b841702f6090404781f90379094605e87030e1221e43838a75213a220c27281490e0a29dc37c8a470e2e25ac304809d04a22b2c55e80bf087e10d439a8abf0e32105c3fe807d0a6a15d238bc7090e060dac1ae817b08df180c12440bd8e061c2443c800500024274441814911fe00ac12c80170d8a1f9438b8733018202f42378097148e40e485247e580561c0c383870914ea0b24272814921511c6e38d87e4a14b1c0c384858b06d60db406588790b0e15ec237847908ea291c504807d08ca105c1ee509da0e6420c847c00700b63fb2845c21d16b5420e2c3836d06d2002408047ff8ffe048281ec84d10021d02817c3af176e130c5d6501f969a2da410c8bc69f8b2d9c5d9821916953e2e55483b1176925e60329082918f1c24381823f0c090c5e5e18bd1086a2fc2091c317024521d643a88c717460ed45d7403d8b4e00f42d448df8e121c0c46f859312f1237e384870311be282259ac36b06d240f242dc59510b52a9639e88490ff52a5e38c873490bf1c743f9474d90ca1d323f1c85f0fc51c7e2ba87f70e3e1d3409940fb81f61cec0914a8790a620fa516c2a10cc128a602d905094370da41ae8633057126664cc808c80db01b40034875918e0eec43a487f978a2f7c2618bfc83df1c24382870303de21fc53b4a1580be001a4d8d08f06f126965ca8bfd06d20d7485d49798b3223fa4a9cbb7080a2f6246fc59511bd248638287030e0e29e43848a770b16161c1f08a0f0b2600b4551487f8ba224da0f7c7090e0607ba43ac3b117851b1638487070b5e1c0c53a888311fe28242cc8031154507be2e685d31265038e38487070b16161c1ee85a680fb038c4bc863b0d8a164403e87070e0628b43848a290df2162c2bd836b06d207bc839887f0292139433e88470e2e1ccc4168921136221d412e847b018202fc30e8029012e179c0de802702f611a450a4921a18a1b120f7c07d20aa1c0c3848a290e0a28bc4a985cf124226640f7800681c701f482a87030e1228a43828a2f12a6173c490899903de038c003497980fa4154381870914521c1451789530b9e24844cc81ef0e0e28b42c3858306d20d9414f89a5096e25e443f8a1b14f718fc7e249b18b160db41b58369006e26c40de40e38e0e1c0c51682c9057e21fc071803a94470adc33549ef8046001a4e0cb9901ae2fa24d9c86106ed268e06b8bde92a741545ca807d166a1c0c4728979050e2bb2472c36906ca0a62451c3d9071122361bd8861a11e056a3cfc7090e0e06cc2d4474780c63e2a0f7c1ef0d8a164403e90550e0e1c0c5168705145e1c2451486f90b0e0db41b48009152e2a9453d81010b9e21fc49084e5059201e433e8875109e097423d80c10e231c7439c41ef8d8a164403e90550e0e1c0c5168705145e1c2451486f90b0e0db41b483650052040443f84e5059207bc43a807900ee248444685cf15da427406d863b0e8d07be3838703145a0db41b480290b0e040443f82c909ca0044362879f0b2241543828a2f0e1228a412e847b005a07bc4908083111a1c444bc82970c7e036c578471186ca01f41b4829883df1be42e781ef0c3e2ec441683770e2e1ec442387110cfa1d7c31f815a8f3f1c1c0c390c30d8b1c1c3818a2d0e1228a4362879f11ca16544309005001201e44f78aa3005e21d2430c7070e0628b43848a290f3e23942ca807d166641543628999000e008c5a9818d002e2a8a42dc02b15451e7e03e90550d8a26641b58369038e06fc3c3c0190d351b1603e90550e061c1c5168705145e1c24514836b06d224842e78bef0b2616544f788e5038e00a402680470e121c0c514887508f641543828a2f1242173c543831504ae01f437c808f152e030402e805f00b61cc44d1871510b61b123bec3930d973e042c742e38b2a425203ec7070e0628b43848a2900fa23942ca90950e0e1c242d4807d801e05543818707145a1c14517870914521be403e89ef08ee164c0f7892102be25e41c4863f21160a5e38387050b0e160c25a864e83df095c2e7831503de187c086d01f0efd01f60aa87030e0a28bc3848a2900fa00a402688750296097423d80c10e621c543bf810d12f2057c49085cf062a07ba086c70300fa013c43f804d10ea1c1c5168705145e18fc086407d801e1c0c3838a2d0e0a28bc2c5858306da0dac1b2807d0c7e25e40af81310256016c04780070527007406541318b160db41b5809501260164065407d801e05543838703145a1c14517858b0b0e0db41b583690526) (ReplayFast.packedGroup 6 0xe4011846f05271c143818a4b0e1225c4304809d1595047e41988010e6d029e1b6858b06d63ee201cc7050e06015c1b5835d0bce17c44b88023049100c638287030e0e29e402b86f90c7600c42c8811f20e622140a482c909ca19f442388490e6620b4053803710f6097423d861d0182179c016802b141e241401c8a4b0e2e0a4a01cc58b0af60e7423440378e121c1c1b6858b06d6032c01c80370b5d029e38287030e0e29e431d811f20e6221416480310b221be4272867d108e212441687330292015c04b829910f6029c05489711496094c23685f10c390a6612e847b017d0a4e2f88970823f00c4149811f05321e7c01485910e0a1c0c3838a7900ae1be41b5835d07022214025804f10f624140a5825d08f60b1c0608737000e200402e80590ede20cc120819f0c3a23244b843818e0a1c0c3838a7909ca0b241498029029218ec01885910d450a6600482938062164431d87050e061c1c53c86f906da161c1b48365020222143bf8293052e0d4c007829886a71c0c382888506da161c2c1836520ca04ac44b80dd096a295a149c7050e061c1c53c836d06d2161c080888509ca0b2431d80310b221be433e8149023e211c42487fb108a21743e9837105260d4c1be8a2f00ae11cc38287030df20db42c1857b06ca419409588970a6e15d420483e30a4a29c42838509160d0d4e3828703023e0a4c37c863b006216441b683690b0e0404442870714f21dfc52b838d01ba225c039838285270dfc1c089aa823f1c1c01887090b4d01be037800680631c14381870714f2015c1b685870b060da41b280310256016c08f8293020222141a98a0f0b262a8c016887b00ee001a1a9c36d023e0d942c180310256016c187d005000d0a4e08f83650b060db4018812b0263016c34d411f802e1c0c3829073110a1c1c53c805706da162c2c3836b0262283c81883df120a008442d80cb10f500c6018811e83df216c4824031802e00c208fc7030e0a00c483988850002001444b836d0b16161c1b5811f0262283c1ef87490042032c04641318e061c148398885023e0dc43838a79059218ec02b86f906da162c1b5830f005a0a4c43d411f8e0a1c0c1b6858b0b0e0dac1f08921141e21ec43a8021019500c63818705023e263c3838a7900ae0db42c5858706d60da409881ef02020f844428a0f1242164c43d8aa3019600c402c8905038e058c00341ef8e061c1444b81470e0e29e402b802903de0b2427283530b2616545078905009a21ec12e90b086a71c14381870714f207bc27282c900521cf444b41ef82621c14381870714f2015c44281ef009e24142ca835283df1c0c3828131023e263c31d870714f2015c37c858b0b06283c23b859309c61864482825b058e19f44238849105a187c2e2899d03de28bc214864f80be1a8230ccaeb0e061c144428045000e016c0668b0886a71c1438185870b0612d443c8a5682631c0c3828897028e18ec3838a7900ae1be41b88131141e11dc2c984e30c3200a418783c306a60b1c16487c1120a221442480490e66030443d461980ae1c14381870714f2164c1b6858b0b0e0dac1b4810115462214016861910f504c63818705023e263c44b870714f2015c1b6858706d2193c080888500221d240988b35120a216c036887a8e931c1438185830af60df420b8a5701ba18d45748af315ca148c2858a708c9f1c14381870714f2193c16382c9120a013c442464f80521c14381870714f2015c327888509ca1d242ca8905009a21ec12e847b028e42b23a4c7050e061c1c53c864f110a1394014873d828e18ec351c6f90cfa2134400874101f1193e1e587050e061c1c53c8057009e24142ca8bdd1786193c3198bf48c9f1c1438185870af6194426182e189aa299a08fc7050e06225c31d870714f2015c37c836d0b0e0da413f82c5052e193c1b8811f110a0404014830f141e0df482a82e0861f11dc2c984e3110d0b8614b836d06d2161c080800d0e0a1c1c327837d0096013c0b489990129047e383870504fe18d414b864f061e1c0c53c82c5028e015c37c84e501b62bac56f8af30b26283c1be8a2f20aa14dc57686170b6603dc2c787410e7a2024400884910821e8c3a4885506aa047c17086a291074194095487995d62ebc2518bdc8fcb079c59943838e0e1c141b48365000e0e0c00982990c9d1e7600683cb07111dfe0a482c909ca03dc81e867c8edb2e6c06b8bea8e6b04e412446c58d8a1cd417482eb16c91cd65bc82e517391c760838b128e331c1438186b68e2b1c743aa46c595f22c4c1738afa8a730f2c02a433980ae1c1c38189e30b2a234a12cc2eb03a107ae5a98bf505522e4a0cec09b159102f6031800680af1c14381870914ee1c1c53a909d1106052427282c900ae263429c858306da0d940958719017a419202bc7090e0e07ac2d487090e0607ac19c805711fe23940aa873502da02f438187070e1229d484e8883059213940a486c510f200ac12c80f9033a1cfc418876c8d8b162c1b6836b0c310ce60f58719017a42741b4836500a20a640f58719017a0ce202bc1eb00ae1c6405e909d0b16161c1b4836507c2014414c833980da059a07dc14901f5015e38c80bd213a015c36241eb8e061c243f280bd213a0da41b2829902aa057c49980eb0e0a1c0c3848a77062a1c643f288af0e6a02f43838a75213a))) (q (q (ReplayFast.packedGroup 6 0x874204409f87c6160c2bd852906da025c828843d0812227404f893e87830f8c2c1857b0a520db404b90510e0a1c0c1e0821d087a0e744af895d12ae1a4c38e44a7875e0dda237c5f30be2015a204cb0d0a22301a1e0cb0d05d6301a1cec7090e06229c45285ef11310e0e5108a1f0b9e24721c0c58f1f020e521bec4250bb90d4e4a389f50bde27c2170c5830b0e12e41b48365053e1c1c5728bd117b22e945958bd7051e12a43378980852716ec2fc83ef1f52209212dc93b1f6625820f7c48f04e2032a0d0c47d2085067e242853d0b190676380861c81f7094c30d40f9801a228a06ec01d0161036e099851310be1d5203fc289051e3552039c2c909ca15d455280f68063005406481b500a900ae0188073005500c603f8009001e00c204dcbf104322d4a03fc02b002201ce02c8f8f005501c63b581748097001c00a83de807308c40f0402d8e121c1c7eb402b805a00ac025803907a60f24018406d80ba001a018c0310e0a1c0c1b685870b060da41b2829f02020e0c25c898f110a01c45784039809600b401580310e0a1c0c3838a7900ae161c2c1836b06d20d9414f8039131e165448281c70796013c03684b9110a01c606f8a56809700b438287030e0e29e402b8a0f0b26425c01cc03117e62ccc382870306d20d94237402d82aa00ac01c80310e0a1c0c3838a7900ae0db42c5836b005a21ec065800b0096283c2c9891300e201bc1c4404b80621c14381870714f2015c1e583d3009a01c4482859517e500b6016800b0052015c23d825d029600ac1c787050e061c1c53c80c10e721e9c3e3804b141e164c27183c0809700ac01c80310e0a1c0c3838a7900ae161c2c183cb07a612e452b804b00e22fcc2ca8905009e0d4a038c7050e0600c42c385830972295c02584a5073a2eb2025caf100e22b82016c00f005a012a038c4a115d1012e0188af10e0a1c0c3838a790b0e160c1b48365053a263c32084b714ad00b63828703005a283c1b683690b0e040444280bb005600e4018870714f2015c2c180f9112e037452b84b90792036c0f7402d8e061c141b683690b0e040444280310e0e29e402b802d01f62aa41ce8a8e8057012c01c87050e060db42bd835d005622c40a1807320c900ae382870300e2225c2c5836b06da012c065887b0e0e29e402b85870af60da4080888500e601fc1b880fb141e0f7c0ce802b120a036c5578ae30132026c2048a4b1ffe2bbc2328ad71ed242fc7f3419d80961c0c382858b06d60db4065887b00e2225c03f858700ae1c1c53c8369020222141b880fb141e0f7c0398709151e036c2d440fb89ca11ec12e814b0b2600b406083c30e721e9c3e3407f8e061c141b683690b0e040444280310b16160c1ee84b9141e295c01680dd151d01ce01887050e06162c2c38011001e0f741c1873b141d01c601c87050e0601fc458807100e6001a03fc0390e0a1c0c1b6857b06ba050c832807380220214041807f126d01c638187050b160dac1b6804b019621ec02b87090af6017c038807308ca24dc2f28a2f149617440ce40f986da160c1b2888280971c14381870714f2015c014804b0b261654507890504b6013c026888510f6052416490b281b700c4382870306d20d9444b80dd01b6295c4c7837d053e057c04a406d80621c14381836906ca2bc414f8ad5131e0a2456f404b85c2096c07c83d900961c0c382806d10f6052c01480fb10021cdc06040fb8e061c14036887b05c203e41ec804b04b600a43838a7900ae1be43b788330c3a179c149816d03662414163819e80db0b8407c83d900721c14381804300de01fc036893680ff1c0c3828a2f0062015c38481e30ba217945fd8bb1073a2bb2025c02900621c14381870714f2015c2c385830ae215bc23d847310f628bc026804b010201fc4828885126e225c163831301f603741c040f985c2096c02b87050e061be42c585870af62b1c1ed8bc3081203e430e846d08e6292c517841708c903e6170803117e6096c01487050e061c1c53c836906ca20bc41a88310f4e1dc407c8885009e241416381a102aa11be575829f051e263a07cc73f150a1c14381870714f20b2427280f884b7015c382870304b60974482804d10f50b8601480310e0a1c0c3838a7900ae1be4507847709c60b84442909717e62b1c5e18aeb073a0f0c3e288011066102430e8f6104ba2414024887a88131c14381858b0af6179c221846914950e7601887050e06161c2c1837109520e02149c58b0af60dac1ae8292870700c438287030e0e29e42c3858306d20d9414f84b9131e190452b42e18e0a1c0c3838a790df20b2450784e30052052407c87411002213433d865100ae11dc3a187a70f8e0f0440185870af60e0c2ba84c505c10e0e02b87050e06283c23b80290e0e29e42718149059203e43a187a70f8e0f0c1b886f90e822004426867d0062161c2c184a7070100e600b8038870312e452b429388d209241494039804a015c38287030e0e29e401c8a0f0b26162c2bd8383158e2f0c1c08bd108ca10dc52543838072425a149c7050e06292c02b89710be20a4a1c0c7030e0a00e4507800110ea029e20b838880731c242c5857b00720e742328017206e029c38487070b16161c1b5836906ba0f7c1ee85a902f606f41208001000a07e420b808e80731c0c38280a710f61c241b5835d1496) (ReplayFast.packedGroup 6 0xdfe1bf83dc834306847b488d28343068446b41eb81ae2e020d0c58b0e061c24301857b0c0a08e42328fed0e8220b438187090c0610ac302820d03d608e43de8853100e274c47a858f0e061c2430282390c0615ec2d9868f034241544d148f58e121c142bd88f50bba163c0d0868e93a707ac38187090c0610ac302820d0f7a214c403870503aa177c47a89bd819e035c57448ff89420de247ac8ff17291ef638387030f6e1d941cc89bd02ed07ae7b488d30e061c243018605041a10ac0f58fff11ad07ae46b858b0e061c24301857b0c0a08e42328fed03d61d06382870305fa26ac35b41eb8e061c24301842b0c0a15ec11c858b08ca01ac4e9874103d623dc47a873d0f7a1a861ca83b50d422aaa39ec4c30e7923d638187090c0a07547b4835d06d20ae4301857b04720834215861f11ea06841d48905205d274e606894b13a51d0638487050bbe161c2bd84d50e06180c3028f6906ba0da415c820d085607ac47b887f0b66163c40388530f6e1d941ca81730752061c3a0900083d71c0c3848605041a180c2158f690e860e640f589d30f79055e144815693bf255c02a47bd8e061c24302820d1ed21edc3de88530fea201c3b4858f02e616cc0c7867d1fb22cea4e9c7030e121814106860308563da43a18399055207ac3db87bd173a214c3fa88070ed2163c0b985b3031e19f47ec8b1c8e5b1e6439649d1a04e05da3a0c7410f89229e5b48b6f075e2d9a04cc8a7013221da4d0c7070e0626847d8803a9343194c32c89a0939f1c1c3828a0b0d2227fa4e6c36d0b160dac00480ca93932f1c3078bc49387165446e48258cde197a3e3c7090f8e20942cc859513e1209638487071486165c4f94741904a1d024dec4bb054219aa4adc19502e9210e411884290af208c42b48258cb2209245bc7090e0e22dc4ad859512b1257e383870312be194c4ad49ad81ae2e6a4d5c5211fd9267e15488249333006400348a5914a28e243dc87b1809265e2c5858706fe0f6a4cac65720ad217e383885e8f8f1c2438387c69323096c3b64971812e0d741b582490af6162c234858709aa212482b84430cad236646c8b7692af061c7e7494b979a252c606493b92e22d7a491c7090e0a28cc51b85cf124523de5e18bf509862f72461c707118522fe5a6844316b522d64ab893b178d21e67b9901690bf217c43c88bf0b2622d2461c8c311b723dc2c988da931f1c2438289590b9e25724c6c98d042e087c5b9498da1162d0a4c0c36d0b0e0da4000800b020203b24b8cb4d09862d4246ccb6d09862da23a0c7070e8223624b5c59517dd258e7bf877492c3079c0e84957887a110c5dd4955880a3efa4a5c4c317d9251e2bd858b012e11a46038bc717aa21ec21b88fc90f72f1c2618be68e831c1c43d877b0e8124ee21b8bd49273420c07648d990f627e42ca88d8926f163c83b875692671b7482b49219242429c58349218a1e142c58148fb8e0e1c0c02b8a6f0b2a23ea42dc85b15a1187e30f861d0e0a00ec30f86931359244e384870500ae29ac34989d2921310145d749078b721aec7f786a5203a2022482c0110711240e0ea85de91ff16cc2c743538e121c0c1a948fd8e0a1c0c51b8a390d2228c247acffd02ed1cee38287030e7618744e88691139d23ce420882090ab1c243818c0517b22fac21a850b10a923c62dc86dd0e1d23be7b587aa91d71ea41bd48e587fa177246fcb0917a216fc28883f290ab3ddc4ab473b8e0a1c0c39d89cc8e1f1a9c387885491af2e0406b8bc091a743045a348c58b723e0a461c7090e0e27f4534859911e9217e384870710bd230600e884690930d741b482b9178e2f345e58b4d10922e0245eca4912b622c62f78a428caf1c24381865712a922be383870300ae29942c989fa914b267c32a8a3491471c243838a5f0caa269a43dc70910f5227606b8ac49133035c5cb48978856221e1068608910b2b1406b8ab68d471c2438387050d45220e80d839890f723bc3bd89f68f8b1c1c381805711be1f142cb8a0c90f316542cb894a90bf259c45e85991291216e1ae836905722b2c5598acf156e212636e90aa908f04e407848458e0e1c0c02b8a650b2a23ca41ac3f50bb91ec63fa83af0f620dda34ec46f0e121c0c4e285ef13911a5e34b869d0055202e405858e904b1c243838825135e26542ca8996905b2e7406b8bec904b1c2438388c3118a164c460481f801a3f72407cfd102e91fee5bb836b06ba0da41b28b41215e2d8a3e9c5c30e0a1c0c4af895d0d261a4480747c791d223ac2c988d68f8b1c1c38188df1205096e383870304b51f06384870712b625642c989468caf28e42f78a3284b7096c32b86550ca624e232bc7030e0e096c01d865712c51dfe00e813901711dc60f185de8edf214c40f476b86d20d7415c81eb00751d5621583f28e93301410c8b5e8e87401c0bb47418b2623c239fcb510e7b0aa45c6473b94b61a4c52e47399fa205da39bc80f0b1d1cce403858e8e3b12ec1cc46a394e623f42cc8a068cfb2d545fe82a91729187e382803b13221a444c9461d8d3e1a640154619827204722b8c53714821a4c51f456f97f210d45e245378e0a1c0c4e189c90d22271a284c70500fa26fc34889bc8973101458044098b863eaa1e0c9090bda241a04fc36b012e0d7412383e30b0615ec1b283050a520f0404f893d1386)) (q (ReplayFast.packedGroup 6 0x4421448b18b0615ec291858709aa30144a38aca90b7068401d809920ae216c4b8844312761ef610f8ffe8077161c2bd84d500c622c42c3857b09aa0684384836906ba415c15c88f716c22e74606894b055200ec3de89a691ef0d741b482b90342161c2bd84d520ae23dc031858306ca0074423852706061f044d183fa92bf43141bfc0070b4e162c2c3907f06fd23de0d0858b0af60d941ae846311ee00e4507830291ef0d741b482b90b0e15ec26a88c11fd922be5ec84c3179d227649b81588ae320142c740998132235a01cc0630071026604c86370ae2271445784bb105a16e447b858f100e214c3db83990886227247bcab708863e0a476c705171a2e645c38b950a161aec51f48af813222bc3e3c7070e06288a3e0c2e90d4301ac0f04571813222bc0bec2b7106902660be806b0132068447683fb0ae222bc3508521213e06840be806b11da0fec2b88099115e1a842908fc10f82110c7b38ab68f8306840be806b11da0fec2b88099115e1a842908fc10af6161c26a900300d60fdc3e0899713dd1a863e38c068ae305f403588ed07f6161c2bd84d5013215c447b88af0d6a1a8247bc8b116c123b60be806b0b0e15ec26a858b034211a445788b10462078435a83f903ba007c0438006916308c40f0836506ba23b418148af8ae2234a3e3cad1088627d23e0c8a50e121c1c3e388af02f2195c3e08653116105f64e285710132257c2c581a10af6118c38287030b0e135403c884513ea25ac03382fd0d6e078427f817d114a2f64171c5bb1f5d05f62c3857b09aa162c0be8179000e0b8c47b87c713f70f6c473c00d07bd0b8e3848707146a28cc17188e692d706842b8895f138a01e4422896b17d62f6458885bb0a1a3eba4b5c0990b1606842bd84630ae2257c4e28079108a27d438187050b06149435b858709aa22944b584c31fe925ae38487070e0a28d432b8a3302f2075447389230bbe25aa4fac5870af613543848707181a2fdc4a588a5146a195c519859502f2239a03cc58b034215ec23180630462007c05a807903b9257e2c581a10af6118c2c3836906ba2d6c5af8b4f086a0ae426a88a4927313fc7d748a593421c1c38188a4915f1c1c38180571492164c4fa46a180c61a82442c20103bd211645a8435157d1a86118801f016a076403cc079000d02664e281a10b1615ec350806b108a221447b802301320784118846907ee001c4cb876d0dba130c3e28ac502f2110c4d04099938a2114442802311ee1a8403585870af6135434681a10b160d941ae830311da11a400383fb07ee27344cb811501e21db438186dd09861f145628179088602644af4885938a2114350806b0b0e15ec26a81a10b1622140f0823108d224e4381858b0b0e015c51c8443158e22bc30783db1fd62b22442c06b0b0e15ec26a868d0342162c1b2835d060623b4234888512731b743b648858e06221451c48ed803e04e449c8006908b161c2bd84d50ae20dac1b48b5316be24ec36e876b108a3f640df46a1938a161c2bd84d50d1a15c40d087070e06162c2c1836b06d20d941ae84630a4627ec47e88f705d20c0c03386a10dba130c02b8bcf0c1e10d45ef8a491fb216542c988ed13ea41fc0e346a18b722fac5ec84350a161a847cd83f291fb162c0d0857b08c61a341b2835d11fa1cec45a843506062afc507c06704621dfa4fdc5830af61a34291858709aa24ec5a7843511f927de01180f0906b08c400f81848f7b17bc2f687428e7b42dc1ca4735a16a0dda347c5b90b7e2f522b8c73d0ae218dc416457191ae1cf42b8863700d605b40d085830af60dac1ae873503c2092434783fb13a6149a347c06b03c2083421587bd10a6201c2c787090e0a1a3c41a88f48e6b1cf42b8806b1fda27142dc89f707f6045439a89f9110b110c44249f98b1e201c42987bd043e22124fbc73d1fda27dc2b84735803a1cd24fbc06b0342162c2bd846913a7007409c8735800e420c30cc0eb0cce03b22b8c5710b1606842bd84630e7a05b42c186190c6e2fb42918bdb180e16ec39a8bf71626143483689d28e6b0dac1ae80670e69274e38487070e06290451e8a3b0b2a17bc7e746198ae23fb417e882c8ae3235c39e89c513a60ba62c1857b0d1a148c2c581a108c614dc45a8435170e2afc03186190b0615ec34685230e062484581891305d217b44ec45378a6e18742b849d38af6162c0d0846313a610d44f9cbcf01ae2e1a4e9c68d06ca0d7418180670b72163c40388530f7a083410f877f110927160d09056932b015c38487051329269635d8bf28ae31c1438185708ed7015c3b5860f134926564e28693148926461fe83ee92672e5c1548c04916f2f1c5e58bc3179a272436e80568e6b047439a81e08e7b161c2bd84d5034205b41b5836906ba1cf415c8fed00ce212642481e090ab04e4835473d8b0e15ec26a816d03420dac1b4835d05723fb439e88499182092239ec16d03423fb417e85870af6135482b806706ba0da415c873d10920fec08a909510aa11bc4c8485582da161c2bd84d520ae21241ae836905720dac3bf80f110b6005c10f81c5116d21260b6835d06d20ae42c3857b09aa1c242c588c1206d1cf60b685870af61354424858b08c620b42c1857b0a4605b482b835d06d20ae442a893304b600ec237873d1329268e05680af01e123d62d985b917f1) (q (ReplayFast.packedGroup 6 0x182c3aac4ff0ea920c62618e39098212f425d81e71ef23dec0e781d1065a2034810858f1f521c2c3468307168a00941d3842b07e60fbc286850108020bb43cb857490470094832481d886e0e62409c9b50fed036e0a280da813f072404f4073829201ca400c5e710891fd601d88a68f4f00ec46c40fb8e0203ea3ccc8a300ad14e600685388dfb00ec80f4123828e048a33dc6ff0cf504860a381208ddb1bec37646ef8df61bba375c6fb0dd519e637f86788183052c06040bf829602fa07bc14901ed1b1e37e86c68d931bf4364461b8e02186a3cbc7a70f2d1d4e40087528e4f1e6439347258fea1c923ecc8310fb11e0641887808fe321743f8479190ba1e423f7c8650fdd20464118838901b210440e44e790a6139a401c85310251c8e42987228ffb214441b47f990a220422c7c80d0b1d15d640185748fef1ff42ba47ed8ff215d23d1c7f70ae9139e3f684e686ab1e8c1aa47a18f420d5241fc6dd0b7217ea099c145026504d60a28134826f051409b477f8b721dfa404c013071500c600580308533052c14c4113829a044a403c2d320a5201623788ce8197054c065412b829e04aa317c7090c5d18b6384862c8c571c2431547cf8b860fc23e0c7011ec104060a881008db31c1436c46f78e061bda345c7070d151a263838688828705340a146f58e061bd2379c7030de51b5e38286d68f7b017444241ef82a607ba3dbc06b07f51e9601d8b688743181c1d0860d0752166a3cfc60d0856181a3bbc3550aea40d43d2473981ae37920c5c18b0eee3b5c6ff87391db11dde3b280d71e7a3cec0f3897b0f811d9606b8e1a83171ef40c58ef71dde3814772818f1f9e163c40388530eca1edc10b8ced02ea0a8406a879f1b7610ac23088c10e3a3b2a0c5c18b1dc6380439cc18f03ce22720c5c18b0e721d5e0f38f708e732c6458d858f101221043bb81cf03a607940f4873905560a9441f418b8f9e079c2c7880710122014429884110a21d943bb875703a2062c423c16f02b1062e0f38215041e20840ba8b8f1722062c0ae8307107f03543cdc35505da1e3c3cd47cf842e08347018e071982163c40687f50f9e22944cb850d1b3220fc150801d0272211c3be80eb09de158c23084d4907f163c4038853107e197c33786351c11265e1f980d5085625ce3be8d9891fb1e6c1aa48a58976130c4af8dfc8f7b0aa445288fd01ae3d2c3de8973039625ee13c870a92e7063c7e9497186aa1e9c3d248fd81ae388a452c2a9109222942c7880710a61d9406b87c105ca367c47e817692d704e405948fd85b6163c40687f50f9e201c4298765042e331c47e84ff10a9257e230894780420e9a47ec217198e018410683f3085605d40ca8c43002a3e4a476c0590186023a46bc6b70d72175c469c60d0c0921de43b88b190aa3672457c77d1b39229642480d71c4121de23083a690b711843be484983ce163c4048805108221443bb8757105f074413c815c9043063c0ba47c185521ef62c788071012034c42988410eca1ddc0ba8177202e06540c7820d198e310c6cf8061002a04e406180b08f3f03547e78dbb041a085c3be8cec8eff16f42d88eae8efb01843bf46b58b7e130c2858f9e8497163c7b78820848b09141ad824a8caf10141bb436d8e0a301c59b8bf91766300c57786bb09520a3c4c141a18b7616c45e940e38f3e038a04cc57b0b1611a46028acb116a229203cc93316b500ee01d863711ae01e401d806b0af6162c0d0809908d205f64d583fa813301e4035803b013205f4118801f0072060435a81b307f2105c0714079813205f485f85870af6135401d81a10e121c1c2c5858308c601e44e2884506da149403382fd0c6a07840ef81e30b4e16a41d4818702f222945cd8c091676055c30cc39506ff3dfc3ac436d834205f401d8079138a21142c5857b08c602642c384d50e121c1c382870306da0d7435b82fd028616a401180f102f2195c7fa84c313590ba638287030d6e0bf47f6417d80760d741b482b90b0e15ec26a81a106d63fb403382fd109100ee46b809903421c24383858b0af600ec174817d08d2186403583f7056e008c1bf81828c3320b438380990e1200ec38182e9056e169c1d490bf0cd612ec31985830af6148c2c581a102fa11a43478619108a1df230cc36506d20a6c5cb8be717aa2b2c6018b370a1610dc144897a85d320b401d809905d243140c389c50b721864221846f1f9e2aca30cc9f911a50ba601d809906da161c1b4801d05d204e430c897302010ba64e282e90f7a10ac04c836506ba0c0c3e0820d1ffe234a3dec01d00d6160c2bd83f707f6149c09c800700f602ca174c09903420ba44178c0716c22b4442287bc905f06841ae836b05d209242c1857b0a46162c231803b01321c24383836906ca415c3e088450606019c31985a70b5241fc0de8fd911da035c5a887bd15890ba62c581a10af6118c04c836506ba018c1748b6117b641b47ff820d03c21dfc18142e98076018c0d0836506ba415c17489d3060500ee0d0858b0af600ec234885b105e01ac1fb80990e121c1c011895e905f20b40d088b1108a160c2bd85230132162c234858709aa16441b2835d11fa14dc45783030046019c00389cd0eda1c0c37c858b0b061b7426184c5097e00ac02b8a4110ee2a0c281847b0aea1ff4418882f214617142e6807d11ef) (ReplayFast.packedGroup 6 0x36cc0c68a48968b0f241d24b1191b2365a576cb4516221ce413ac1e715da1ccc7bc85711efe2a1c7bd880d1f8603540e881cf204208345c7842b04ea182a5c7cc990732391a576cbb103ce163c7bc87df1ef620345c7842b13f20ff41f28aed07092ec61d481e70e6615c47bf8fc30c6a0e5c71c8b351ca52d165888b01168a2ec41d1842b193230246f34c99880a3eea604cbb118030e8c2158bf3971e163a5d8c3a90792379c5a4c7a90cad2d160f387330b1e3de42b88a871f523dec4068fc301aa07440e7902105b6083441b82758db6198432d82bf065a1a340ae8159060e09d412782ed168a2d225cec01107160e2427485430b192e46276868a971f3ea45c3c3ef16d30ff44824b498f224102415c7c10d8e426c4154b4381ae38da588cb01098612f42608b1116652cd6144815c962312ec1d283a707520f24215858f1ef215c4588908d1f523dec4068fc303ce0fcc1f78a3d03a2073c810815d02b214042008b49060e0cb412782c10eed2cce06b8e389623274c6f34b018bce17145808196961f3de410b8f7b039d2c360c68fce9603179c57dc5c507c61944346818a92f70ebc1cb486b86f612541f8461589fe0fc219bc217039d0a8e08185710ffa3de44068f7b0b1e42343998a8710061a3431a83370cde185c1518614866f3cdc2538f22854707a432f865b05421bec19b86ef030a060c433886b041a061c3c881d30b3a0bb42e782a304ea25c43238c008c2b073c2ec8615041a164c4bd818495f3101406b8ebc95e3130c51e8f1095af297451b835510ba163c3ef8fa90e663dfc346801301aa0aec6e884c3108a10cc5788ad707e12bc600983fd07ca0e34576c49b09312b5e280863500261ccc7bf8aed03c607a40b381a715ae19bc79b8c9915df0ed41cb4aed9ef220347bd8733100607442ec85db0c2a0c2c2c98ad695d703446af4ad79ef23dec3998a870cbe196c15083370dde0614433820d0f22074c06b82ec90bb163c7d4908d15ae035442e8dc9080a0fbc572c42b15bf0e8c1d486568c2b185c81081cf03a217642ed820d065a18541858181030e168433786710ce630043bb4ad781aa0aec428c0d11a41124600981e3156e061c0b34355946e3de47bd858f1f521ccc54388031efe297424880d514ea083411f81cf03a62b5c57186ff0cde19c43398ae506aa18d46e98adf19760ebc202885086ab18d41aa8cba95cb2b8c3378a75047e0aec31a8adf080a03446b98a3f19592b8e32f8a770542061c0c14adf9e26207467e4ad79ef23dec3998a8714ea08340e981cf03d2079411f858f01aa3ea4401863514ca1bfc33786710ce621745878cbb06aa372c20283f107de141c280842f0eee0b7c6df4355801e2c3c0f481e503c6059c0c38dbf156e0b7c1f883ef06aa141c280842f0fa92ade1fe85d107120ea42cf44918b1e3ea484684c3156e20c431a89a315ae0fc4286849106f6370a56bc40515a1268e26185710ffa3de44068f7b0b1e3ea4399880300262b5c337886507e20fbc248842b0c92268c4fc486580260ff41c6838909360ea44324ad781aa374a56ac3bb18612b4606a8dc29593004c8324ac581ae3aca55bc4bb0b1e3ea4547c3a708562a3a51fc4371f3a0fba51bca3f146d2a9609c80dc947f297455280d7156e2b143998f7f150e29d406a823f147e373a562c4c31d912ade4188a5c95573c346e784050a1a3ef217ac2f515552a9642e8aa4955f10ac7dd4aab85f60dba552c0d501a2347a551c6f10c052a3e24b83f2950b079c5234a8381a234aa53dc5711f863de47bd89c583ce271253cc3b1072d29de32d859d0db618342e888530c0529d60c281810542198436d860b0c0a29c62408a5694cf10ac33086db0c15297651d8a5c94cb197c1508183030e16842ce83a90ba2297e42983a294bb035c52dc0d11a49295e137904694a7035c6fe4a4b880a128c1bd4a2d8db628b2524c6351491234e32e859d0db6234a524c2e502ae374a523c19902b129061508184947f0e6421b8cb69477079c7bc8f7b039e08342b88fc3004628ea51ec40506f612441f84a3b830228e60c38158946f035c7784a359ef63f0c4e24a33830e0602518c23f030128be1d183a906ed28a60e783ef0bb208343cf4a2386521b62507c185030608340c381cf1fc605624fcc1cf0bb20834306860693eb08fc3be438789360e1a4f7c75f0ef227124e9c405139b3e641f749c582b2073c0c389a7841a060215dc05b1f8d065e0cb82ba934709fc0f1816a91471ccc543865e832f065c45180d501a2345230bc61703ca17624cbc0d71c85233e3ea88689147228c7bc8f7b0b1e3ea406b885d1c72233c3e783ef09fe10ac21b88d9199925ee150865e91b31df442a820d05b6074a467ce390b1e3ea43998f7f080a38dc007907b108a10dc66648a78cb6166c36d860d0c0522961f7842b074d228e26180d710ba38e2442c4910f9d219633786450b9a166a42ec0251061065e0cb873890a710ac1f74851886e0e5c7cd83ee908b0e4c420c3ef07520ff41c44831801e41920cbc1970577034469c419781ae1a340f388311ef215c47bd880d1f86073c0e8902101aa38fc5a2870b06660aec0cb48398db6196a0cbc30705da1e3c47e819702b120c60f380d70e66163c7bc8a871f523dec40681cf03a2083416d88310cc21b6c721883791ae))))) (q (q (q (ReplayFast.packedGroup 6 0x183c399858f1ef21dbc7d48f7b101a17dc1f881d30baa1b6c27f82db0d721ada0c9c4c3164e2c9426084bd04320dc41fe86471c2e03e462081918e663de47e78f6b1ef606440e781e90325191e3998f7910061dbc7bd880d033515ce38981ce895b0f141d1429190ee08641b8868d0e66163c7bc876f1f523dec40680d503a60b6c10d83ef07e210ac21e84ff057a183c012829107cb0f241d142bd8baa17dc35c86db0d6d0a466d088551991086e10c8f791ef6073c0f481e503a6163c3ef80d50ae21ff4399876f1ed6101c2e885d30bf2086c2fb83e50df6126406b80d11f9e05dc17682bd0caa1e543c9878f0e361e2447e82910ae6191c25648af8cb217da43bc4bb04321ccc2c78f791ed61dbc7d48f7b039e07940f48877004a2d1243bc4c1097a22bc380860f0c221744598887707e122be2fb865902ed20a63748a828eab132442a85190b191ba634681e70e66163c7bc85711efe2a1c7d48f7b101a3f0c0e781d1041a085c10c8215041e1d5442388af0dd203542c88973072e0e641d4846b08662da42ec85db033a0c2c41488630f1e1bbc17682a90cc125ce06a8d0318fe374407c83fd16360fba457c1e70ae23f0c42387551ef23dec0e78219042e08342c78fa90986340c3748c7f01f20ff41f783f1085614343be8dd0908f06340ac4755804a163c7d486e907920e8c2158b868dd3079c7bc8f7b039e086457d4615843a073a29ac00d07150846283843907e5066e3078211043607940f4819a877f0fbc1f8842b087a13fc2868b111979066e203819a8437086c37485f68423183c0e881cf0bae176419682110a6a0c2c0cdc4010eee1fdc33987c30b3616740cd83be8be310d41cc4445886a0e4a217c3ef0be2176213ac0d701a234ba050c68d0bce111430a82750eaa1ccc2c788471ed607940f4842f0e663dfc0508025003a005c6628cc314f23042050cf791ef6085c0509016885f3ea426184bd098200947058b27164a00742028c99198a0fc4217821710ef14043eb8176908f1d542c78f791f523dec40681cf1452085c202801d19851d562f381e70e66163c7bc85711f523dec4068fc303a2073c8108a2905b6083410b8407080a100439c80d5004a1d544238a668e73130c25e84c1004a2a3a30ac44516021a3413a86150e7221dc0f481e501ae009458c8dfc90ef185439c8001199a163c7bc83c91f523dec406838907fa28a239cc4c301ae00946fe46158002079c5c7858f1ef2130c7d48f7b101a073c514821707fa0e241e4801d1092339213ac4450e72185401282748c2b130c0128b32888b2c04576887712e6111445781e903ca27e42f3868d0b1e3de47d48f7b01aa074c16d80a114a62c647058cc5080a18544584a538b1e035484687331ed6294c1d183a902ee0aa415582a505da1e3c32b8b21163e23f2050c0d50e662a1c7b58729181205dc21d82a905560a9417687950f221d4c43381330dde028432d814b0dfe41024b9c445115e07a44fc84c30976163c7bc8fa91ef6074c16d89731562382c662840507e213fc28688b092e71ccc7b584c309761a340bb82a912e610ac1d38dfc92e7163c7d483f30a1a3022222c9f9115e11140f481e512e61a3458c497393f2111410b820d0e662a1c06a89731c1633146ce8d1f99322c6e215877c92e7294c4b94445842e083425d84c31562382c6628059193211142158f93188122be4fc88af1ee2085c10684c30e663dfc543839901aa10ac4b948af93f23dc410682171636382c6628c9901aa10ac4574b1b842e08342c78f791f523dec40680d514521014661885b1b352ac61d38a538856118464c8cc290ef2c045768d1f03d20794558887713f21a345298b198e663de47bf8f6b150e3dec1cc80d5085610dc4b9820d02ee074c15482ab054a2c6c58c879a9a3f2c045768ab110ee27e466649738c161b6c33082a912e5299e7bf8a8714ce0e62666c7331ef23dfc7bd80d5039e083410b8a530732035c215897392e63302558c9f90d1a0f240168b45074603542b1842b089a118455882171ee6074c0e781e918131ccc2c787291ed63ea4052817707e60cd4154850705da04cc3a9879495632ac45ce487793f212ec5a2887700220e241fe84c30b1e11147d48c410f9e14346ce8bb180b63f725bfc21702ed21de25d8b45098627e41ec8c41088b130c5928b27098212f425d87330b1e3de47b58fa91ef6203422281e503d2064c24b87ce8327101c20087d702ee05d410a81930eed1f5e15582a50eed11165928b270bce07440e78a2905b6085c2038401198a1e8c3eb844507e613fc286887693f3079c399858f1ef215c4543908d1f523dec4068fc303a2073c16d89f916fd1d566e18cf710aa1d543be4b7f841a2dfc41b4b8f83ce163c7d48f791ef6203451483fd120a079c3998a870b1e3de44068f7b03a2073c1068fa90ae23f0c7bf83a907922ec42158393171d2ec6106860b16ff1b6c524c8470cc127e60f38a290802101c0e7821703a20b6c81085e70976130c25e84c1147a27e45248a8f99ee2e7c3d187d7088a0fcc27f850d10aa370a524c4bb151d27e60f38a2907fa24145a281e7039e085c10681d12042179c1ec8b8f13f2101c20082bb1492143417283f316fe1f6622287d90fed2e3e1ea83d905b6079c1f1842b07e613fc28688d70de2119442a8a499862) (ReplayFast.packedGroup 6 0x19bc3998a8710063de43e68f7b0e5609e4106823f03a6073c6638ae30976141470a84371fee029483281071b3d14161d383a508560ea41f785d10b350e1e21b81e484f306040c281870542234a0f2c8410729062e4298279070e062c0508e251c2a163c80d83ad193210dc663842d165a2cbc7bc87cd080a0fc427f854f085642344068f7b0e6628a443b81e503d21f5c28288d91b3d0eb61d684bf072d21de42483910cad21267b5884902ed214e13c87330b1e406c7bc87cd070e062c0508e251c1a3854008887710a60e5421b801d198d21de0c58279070e028470a8f791ef61cac15d8ff91b3e331c10b84371fee405c08380a490a70ea47b583891c020ff415483ef02ee0e44424c20d14cd0e1e1c380250f2f10143cb438784f2062c1c340db8aa6036a1c3c0a11c1a00940508e251ef21ccc3e68803150e0e1c1f7842b07460e9c1d483c909763884453866f0c6a389a1c3c3fd00220e1c41bc3c907110e1e050801107fa15c43fe873310063de47bd8e210c6a389c33788370ba2174c2cd864507520e1a41bc1cf042e20ae7fc8cc684f3062c13c47979932163c215908d145d09e60508de883171a340f38279031517f61d48a5e84f310147bc858f0ae21f34406908d1f860fc42ed85d906ee0dec0ae81590a560c44321882a831709e40f380a11ef215c47bd8fc3039e062c2fe8847042e20dc3cb8307002a31da41bcd0d002a32322fece610f2e39220c5c0a10ae23f0c2e283e30d1a19440c5801711050f0e16b868a84f3028413c83c30bf920be40d85708f8706ec34543c38b22079c7bc858f0ae23dec3e6880d20363f0c0e79021041a20bc78d83071c922e9c7858847145231dc20384011f2a10ac1f98399072a13642a683c30f861fda417c1e71ef23dec0e7820d0ae23f0c3e687971cc2211c10b8c8d1a1a0f645b488531f291e5e2b88fc303ce1e5c4238f791ef61f344068a2907fa03e44248c688f2f079c71e8f791ef620ba2fec279014217141f1868d0ca217f40c58e488bfb028443b85c507c61a34328818b1c9e15c47e18883001a079c7bc8f7b039e20342c7901b0f9a171451483fd071208341d48395085610dc3038cd10c6203147da427984f202843cb85fd1e360f2460047f3885626441c445fd9ee6079c0e881cf05b608347bc87330ae21f344068a871f8620dc51486db07fa196c33687f3108e22941d185fd0b4d22961e483d318ed1fce72483c912091e5e43b87970fe60e8c05085c507c61a3432885711f86062c72483cb110739745428c4a8fe73dcc230839b0856079c0e780a117e60c1a3cbc1e701420e9c1d287f3168a1e5a3f9c3a5074e09e43f98877814217141f1868d0ca2062c73047f388563de43e683f309fe079c7bd81cf041a074416d85711f861ccc543880d11ae1b6c32d8461014221dc3378d09042e39723cbc3d30fe63dcc3cb81ce8fe7393463d8937108d1e5e23083079c92085c67c427989763de43e688a5080e079c05084bb1ef23dec0e881cf065a15c47e187cd0d1a0e9c21583f30a9a04240ae8513060e09e43f9879705d921de0f3846110ee211c10b863519fa0f2c60c48778c6a398a435cf790b1e1f34846886a905312541bd48139f2e0dda3e0c3a907451e562c7843711051e4e0d882af0305049609281168423009c1c78405093a3de43998f7b0f9a20344798803150e0844532867103351e2621a8fba8e73009c3378a64893b3de43998f7b0f9a203454381cf03a2083416d81850542198436d85f30bde12741f94701830e11da374c7330b1e3de45438fa91ef620341f881cf03a2176c27f820d05b61ae40c28a2d0d6d127627f86b70d72175a23bc60f0b3d028652e80a088db08ac0d6c1ad0301053e08c814f024e1632204c0d7077f03446a942bd9ef228d42b842ab80460602152c6f108c90a4606a8dd08327035c6d94191804e2d12050c19105220efc34680a1150608640c980d50e66163c7bc876f150e3ea47bd880d07e20fbc0e781d309fe07940f482db057a1c042f6866105520aac15282ed0f1e23f40688ad2832712ec2c787891f520094452419185221a340508193077e2a0c202821b080a2c7c59082190976130c25e84c11c16191c7078025074a0f4c0c88c3e877f0a440f387330b1e3de42b88a871f523dec4068fc3039e074416d83bf07e2176c27f86b90d6e1b6c52482910b1e3ea41df83ef1ef220340f385d908da0fc4280842b1ef6074416d81cf0432085c810908d0326028425d84c3147a1ce41d38f10877f079c1488f791ef6073c10c8217041a15c47e188470b1e3ea40c980a1080a33ec63d8059002a030c05a80b108560fcc28681391b910a460c980a1052237ac6f384050b1e3de47d48f7b077d0a460c980a103ce0a442c78f791f523dec40681cf085e10145a1429183ce17145ac819716ae39342c88405081211dc0e782910ae111de20287790ee642347d48fc310360dec1bb847707dd102620281e703a210243bc8773211a3ea47e1881b06f60ddc23bc3f102b2176424e849f08d61f04283881285230cb47e18f97103605740ac83770bb20c1c160824f08ee408a0c9c0a10d1a09d437488290522064c3c987898432163c7d483ef086a1e223c9c3710435064e14882190986064c3c4c58f1ef23ea47bd83ef07e2074c21e84ff0a1a0b6c4588cc48e37)) (q (ReplayFast.packedGroup 6 0x1f342488f1085473de43e685c5146e2be43e785070a020a8a3f8cf11149635c23f5c58f211a3de43e684bd04e22bc225ec271041a02842e28ad7032e085c25e8a2d00263de42c787cd203603546e88de309860e5c1da8845186e19ce2158f94897b028400980d1000e0184655427184e217141aa8197042e08342c7901b0ce61fc425e80d509820e5c1cc842b0fd60ebc1da8f95185d1fae6e38f950fb30ec461a44c18b1e42345558dc3193210ac7ca8a2f186112f67bc87cd098612f42608aab0fd614341f883f3080e10142008b9f17421f623f5c58f211a3de43e68dc319321fac1dd842b1f2a30c23f8c58f20361fc43f98b1b07311fce7bc87cd0b1e42342488ac48fe3347c2618ac48fd7101444283748fd332cc67b87558a1a3e9a339cf790f9a163c846901b04e217141aa8197042e1d5437483970ce60ebc0688ca28eab085c26186e9892233da339c0d11951185e2618396854b034465242718142004c10685c5054a185c215860713f20e24243904704e23ed230bc0a10b1e035480d8f790f9a004c30b8673108a064a339c0a10c6a130c4d18dce8c2f028420fc01320b50a960508f79101a1f347bd8013041a17141f182a507120ff41f78a290856107c0f1860714ae059a152c9f90c0e181423f82a481c3083405080e1060e185c3398be317ce398410b8d0d0dd21e5c78d46e987ca2d141e4844f08be2e72339c0a104a608342c7908d0ce6085c4b98cf91d6e216c0698dc48ce73de440687cd1ef60c1c72484051932003c514842b03c6181c1d185a302cd185e050820d01c20c1c30b86730dd2085c3aa47d189020e8a3aac6731ef2163c7bd87cd211a03543aa83ef0f9e10ac27f83a30752195c67d88d91b911d5606a840510623722374c7971c9919ce1f1801307ca2d141e48563071211f47fc84668c2f0284106830704a6152c10b80a1060e094c2a5818b1ef2163c39987cd211a2a1c4b98617074e182c83384bb0db61bc435980d50cc20aa45bd8ce30eaa36c230bc42b08c20fcc418850d1961152e7bc858f0f9a42345a18491880a0e8641487ce860f06a40c0425380263e943f940e191fa03842c7908d04a625cc78d425391fa03841298e61042e3fe4686425391fa03845f28f4d17c208340508181030e0c1c20282531e350c1e1068185054206040c38733150e200c7bc880d0f9a1a343e783ef0c2e153c21583a3074e0ea425d85a10dd2198433981e9067640cc3774253802615c43fe873310063de47bd8be717ca2f845f183fd080e10044328491071a0e247ac81d109e212c41d483c5065a16342d0859f0a9619cc33882530eee0b7477340e1841a02842e286350e66200c54384c702da085c3e880e1060e34246878c990cde10ac1d0860b097620e23e8c5710ffa1ccc40185c500261f441fe838913f2181c2308d0910ca343a263c6350e662a1c401858f211a3de440685c5098e229c2028c9908560e8c1d386070c160ea425d860d0db60dd432d8a750baa18f473144c7814218d42b887fd0e662a1c4018f790f9a0e3c2e2868d00261f441fe840708020e244fc86070c0a10ac36d83f3146a061453a82a10a9a197437f84db098e1fac3f487f10f46144c0698b88946b398c4328e5c914f392478b88a71e3923f647e885c945f0eec32b485d90ba028247ec5c506aa065c10b820d105623f4517879701aa3722517cff9145b035465c48fd8142171431a88fd01c228b42028c991ef2163c21587cd211a0e8c3e783a90a1a0dd42508cba81c311841d183a70c0e13ac318848b07c209bc138800b00a2038405b4a2d81aa32c247ec0a10c6a1f4400985c507fa0e244fc860708c21ccc2b880d510061ff447e49f9802618c4137826b02cd23f665b8865197520ae41880a08fa3004c2e28f791ef61f3440683ef145210ac0f183a30c0e059c1378630857b003c7c44107875212ec1d240a190560af408380a10e663dac0118de9043223f40bb45738ae61f424c8c3ef0ba217e2323c4050e66200c7bc88f3071e183c23b859d0752138c1d1864708561b9c2fa45f3885617cc1d384bb0cc11f0633887c10b3520ae15e8107014220ac4c88e14904f073c3898826932310d464c8e0d1ef2163c3e6901b00220792415c2bd0142163c8468991020e1ccc4018f7911e61f3415e80a1071e2cb45978371105600443f98e210c1e1c6c2fc842b08720e8c32383a90ce2166a415c371020e1ccc54388031ef21f3415e80a1105637a41c78b2d165e08340c08185030e0a844fc84bb0cbe19842f986e707de00443f98e210ce2191a4fccb45074a38841d4847690570af4050858f211a20ac4c8ce0d12e72b9464c482b857a028408387331ed620ac7e588fd8552380215ec1070142079c7bc8f7b039e086410e82bd0046007466848d3804e008466842bd820e3de43e681e7101a3dec0e7842f080a086405088d3057a392246bcff91a01234e0838f7903ce3dec0e7821d0432028415e88b19ff2334229ac3d90a69229e3378278812b02540018090914b1134256488382f2283a43bc2d10d15062e22683cd0745041e0c580a1147638940838e0d0b1e3264846842b00462b7c70a8437198e08fc7ca8c4310a70ec432b4841875e195a083c0a10c6a389c7bc858f0f9a406c0088023020e38843f98e1503ca10dc41547f387921fcc1d141078046) (ReplayFast.packedGroup 6 0x163c80d8f790f9a0e1c2b887fd0e662a1c40181e302ce171415281870c6a0c8c0d382a3156e0fbc2158607047e343c1db8c148647004c0f18167030e39747318a350cde0fbc53b83910b410b9615d8dcd05ca3b1a13ccf791ef6074c16d85710ffa1ccc40187cd0142004c0f1816702d60b4c31a84c7114a098413c81a7047e032c14e836506c60c94191846a89231ce433784bb0a0911ae452809507fa108c3e783ef09fe10ac35b83a707461bc4275858c883f2c1c582836e84f328d413c42a3832e3b8a10ac0311ee1065e0678d82818f00c406383ad0142065c00782150352265a0cbc5c5032e2b5c42e858f211a0a8c3f843b78cde0ed42d042a38b8a28dc2c7908d1082171456b8f790f9a21742c7908d15e203541518dc8841f19bc2d040c780620eb41078031018e0edc0508f790b1e3dec80d81cf03c60ee40d481b9098603441cb8d31076230721dcc00f02cd0ede05080131ef23dec0e781e302ce06a413a420f8062083c1d6c0a107433de47bd81cf03c6003c4ab816682e30aa40b843758942192a1aac95704290b763378a76854b004c4fc826f0712121c823427980263dec3e681cf07de078c215816b07460b4c1e581c4842b059c0f18f70841f0284063820f0a9603860d481830c6a003c070420f842a02843288013041e094c23681a9217e08f40c1816902ce0c84165857d06de05440a6858909aa03b210ac0a1060e152c107c0a104a62cca0f4c0d703cb03446aa40e182d2059c16583210539031e2e28355032d00c6050820d01c200c418380c703ca3cb473082171a1a07a478d858f211a195c1d483b1191a002c0dc80c300a907a605080c701c200c40f2801320ca20c20f2c20d03d209e410a8217041e079415242c7819e359a152c0a10d1a3de42c78f7b0f9a203484682a5001e0b1c0dc8eb710a631a2163c16703c628a42028eb6854b202c3c28733150e3dac2c7901b1ef220343e68f7b0552034c53381750a5612fc2628187085610b430586db0cba1bfc163800f02d2059c13f81e304fa28a416e8407080a2e9c3bb41e5814209e439981e510920aa41ba41e59ef21f34009858f20360794215860b0db610b421984bf054a0dd67fc8ce8854b202c3c28733150e3dac7bc880d0f9a3dec00982a90cba05d437f8187058e05a40b3827f03c609f451482dd080e1ddc7fc8ac084f30284183827919a20a947248c990b1e10ac8468f9510a6312a152c0a1060e22c413cc4371932392400982059ef2163c3e6901b070d07a6050820d060e2efc5de8e4f042e083c68082051e16101464c8f790b1e1ccc2158f7b0f9a20348468f6b0c0e1f3c514860d03c607a42ea800f1f2a14bc0b38c7d030e195c1dc83b702ea153c3eb42059d8e034c15d8dcc818f02841068031060e0384063820504f20a9406b84c30b1e406c1cc842b0efa33ba152c0d510a10a462028f790b1e1f3484683a084f3085c21b8c9901aa393415d8daa840b394410b85071a060284009907b0521050607584ef09a9031e050820d00620c1c0708f790b1e1ccc7bd87cd101a406c54380c70282130c06a881d040a083c30b88490732035c1d4846b085610cc30586db0cb619b437f84e30b5a06e413c8db1080a0ec43e78a29152214040f487d684f31df467183b1182508162c780d5211a3de43e6820509223692102c58f2036130c40e908d041a0e64215877d199e292c64f414181c200c40638f790f9a163c1068141040a035484684911b8509c664c83f30a1a370a102cf790f9a163c84686e9163632645624141818e163c84680a1041a0c1c10b8e47149634ca063c58f20363de43e680a100260354063838701ae0aec7fc8cae818f028406a820d060e2ccc10b8193083e0a92018c0e1041a028413887551ef2163c3e6901b211a0dd413c8673075a216c10b8fed0062219421585c51f6a031c06290470c0d00c664c83ef10520e545d48cf907fa002c06183a900b2037402a808f006205040db820490b70eb442d88458e662a1c401858f2036171453a8181030e069c4538829993231dc1da8394875b3c5c1d68c99086e3422339c7331006163c846820d1e523c2c64c842b105206043038187034e183463e83bb0b3d0dd62c7908d1e9a3cb44208f1a84f3040c10680a10d1a3de42c787cd203609e4422821706ea2c6c295cc9907de0fcc1cc8bab174e101c200854d097e235a1d6c58f211a3c5c442867319310dd62c7908d20363de43e68d0919f22b0c560840519320ebc1ba83ad0f9e10cc216852b11af279428948458e662a1c401858f211a171442d8a750302061c0d38885108a229e21583910c0e18342cf48458e662a1c4018844910b3c5c4298c8890cb34244208cf890b7163c8468e4910823972422cc990c6a229a13cc733150e200c2c7908d041a3ca47858c99085609e4414ce4f042e34047ca8a2f18f91d5607082710eaa20a4418cddd019a361a414c75501c209c441480a100263de43e6858f20360e1c7fc8cb501a633a2414c733150e200c1068f2904f2393c10b88d68fe73e5463e427984f218d43378f2e8fd710dc1f747559592028225ecf95189509c613884bd1ef2163c3f587cd211a1d5406a8de3108237223aacdd10eaa3c423f5c4bd04e208342e2858f20361fac1518197042e141c1cb839908561df468883af19f5141e2c7908d1ef2))) (q (q (ReplayFast.packedGroup 6 0x1b9e2e18fba8cbb42440ac421b8e66200c2d040b781d202da05dc43f0b1615ec2488463043602ec5e3865d16b619c45658be70efa3f82338c03b116a19c2339d00d07dd17de21e84351579131e01d836b06d20d941ae84c70bee2ad45a08671931a3ffa2fbc57d0fa63ffc5b0457d843a086455944c78f4a1bf43e98bcc817702ec2dd87070e12086c2d485a70922162c21f857b08c600ec32e84c703723edc33888c90bee15f2338c21b0e121c1c2d385a90cba131c2c5843f0af612442318fb7017616ec01d836b06d20d941ae8b411566087428244c78e121c142c5858706d60da41ee81bd084a131a32ec70904361c141be80e28a03008c15d40bb8e0e1c2410d85a9030e169c1d4858b087e15ec248846300762eec5b5850108de087410c8abf169e3edc00f8fb5153602ec01983950e4e1efa280c03b0922086c280907503c62dac2de8bbb0e0e1c242d383a90b1610fc2bd84630bee2d3c071864710020e544b181ce8c8f007c7fc45f78e0e1c242d4836b06d205b47ff81bd1f6e20021e0c7090e060f02280c03b16d616f438387090b52061c38290bf169e08640b987671ef614022fac2191ee117ce1fe85e48b1313fc16d86b68afb14143d2454b834e127210dc54b0435153e3488fae8a971c24382837c8a5719bc5e545058e121c14282450788de1c24383870312ce17b44b744c597a22eec1d78ba48437161c2c583db087e15ec2488463098a0d4c3fa85bd10ea1c243828fb7043614167b985018ee2073a10dc5870b160f6c21f857b0922118c26283530fea160c10e850104360ebc56345018b0e162c1ed843f0af6124423184c506a61fd443a821d1f6e2af2262c491007610fc5b98bb317aa2f1c5f883af098a2cdc28083770b861ea2280c7090e0a0ff4263c2070bc9131621f803b16e612445ea85c3098a24dc38487050ee20562262c18f0332061c5ad849d154d0f0626083c11219130623787090e0624942f78928897b017c20e83f6893b00640c043538e121c0c1a9846f129217b44a644918e121c1420e85dc825f007c0974439875e10e2235d0b5072910e639a8394861f016418743f180fa1a441f8442f8c021bda204c2630262032a1dbc0af05490eb60098388874309943164323804e061216ec245048e009c1308182854b0d340a1421b95722aec2c642118cde1672084c0a10212086c1084291875216aa129cf791ef61f3447982dc843706a4183820d04a5084605080310b1e42341088291193210ac21a821b15be393a148c211006202841918e49043708641d0421185220c8c204419b89860e62084c32300620844084819b080a326421a821b0e360a9210dcc99086a10ac3998a870b1e42347bc82e5041a0a94517821b0fe63402152c2a51e51066e08480310646084439988031ef223cc4068f7b01423c5c5d58ba70c1e0eb42fc871b085610d421c819b0f823c2a1d6cba71756163c80d820d04e23c2c21a8829034e0602138c20d0e662a1c7bc87cd030a060415081870be6191c1f7410980620c8c108858f211a3de417287cd1ef620ac138840519321f3c21583ad0e36074c0848dd884e31ccc4018f7905ca23cc4068f7b01423c5c5d58ba71c9233e430782190bee17e438d81cf0dce10d41fe819b03c6003c338805904e10eb6106821919a2397451784bc84e3023c2ce80c3032a31da10dc5f3041a2902108c0a10646086c415800f00623de417287cd042209c41f787cf086a14343f48aab0982083438d42718b1e406c7bc87cd04e210142354271872209c2108c0d7075a00c47bc82e511e61f341db899108560e9c25d80d504221c6c7c48cb6842310146e38afd15fe08421dbc733150e3de43e6820d030206140c382a10be60fbc2e884051ef223cc3e683f30bea143437d8dc715fa191a1d6c0311ef21f344068f7b039e10bc20283ad076e11ae21a8ad0876f0fcc2868db0875b00c47bc880d0f9a3dec0e7842f080a1ccc40188f3093a12ec1d383a508560ea41f983550a1a371a1c8c4c30be1086e01887331ed60c8c05081550d1a20ac06b8391043205dc10d80d50e3636e210dcf791ef608640e788f3080a1744457821a8723163c84680d51b4a292c68a4363886a0fba191c0a10026001c191803100b601647bc82e519d203540688c9c864702840098323000d0d56307859b0ca617d2191c0311ef2034c172805b00b2035c65a42e591e61f347bd843d043a0b764c881ce81c3085c1aa40c79c72033c69940318062031c0704279834e059a070cd87019e3b9a018c031075a038210ac4bb0cb5038606380310142085413c80e11c9232647bc858f08563dec84681cf03c6003c0b381b91896195c1d483b10746393a151cd6d019e3b1a13cc215018e00c40508279030e3de42c78f7b211a073c15181a705ba0b941918c99145e31f44228437047e2192191c58f211a0b9480d8f0b108a20a421b823f19f10b964428f2885bb1ccc54388030b1e42347bc87cd0c6a0a942488f1d145e323a152c58f211a25cc78b42a38e662a1c401858f211a3de43e68e5d1c92101464c842b0546129c72742a38c6a0e9c73184bb05b909e601880a104a73de47bd81cf03c60ee210ac0a10026031c01882151ef2163c1298f7b0f9a406c0e781d303c60b940b38387035222c210ac0c7006208547bc8f7b03a609e417280a10026) (ReplayFast.packedGroup 6 0x1f3434a864516da2fa47b481bf0c9a05aa364cfcf16b91a562df87090e060fbc3e7842b0c3a406430445f38b2617cc4f9437d86fa17ce34680750e0e1c142c1857b17be148c2858a6c86fb16fc2c8860f06fa15b641785da86fb0ff4202837d0a4b0c2c1c4437d8e0a1c1c49a8bb306fa2d9c248c5bf0e6e3de438987cd10820cc21bec36b06d207e47b481be86631c2438181cf112e0fca187c15f04150c2e1b5836910dd01d603a88ca85df0aa43a1407580ea240c2864075892217cc47c87090e0a177c0f1905507fa3f641be836b06d23da40df852508560c3c1d487e900ea3eec2df89d50e3218d47e18b47166a2d7203ac30f075212442f9842b0a4a3f6447c8f6906fa0dac1b481bf20aa0ff403a87e90e121c142ef81d50d461f1448185e70b8a063c7dd86950b7e0c2c1988fed02060bbc3c7879110b2219c364856d0ddd1fa61b4835d162a3eec2df8b3f0c6e0ae458e899f16751c6647c8f690a4a12442f9842b00ea08343b187c907da13fc38c877116c1149648184910be610ac1be8b6f0fd214947dd49fb96da240606b8b628fd30df43f48b6e91fb28042ef48f9892217cc82a83fd155e1c2438285c30b76177c1008b728ea32a5c3a84771831e05ca351c3a90e0e1c1435185970b2624022f9c30f075201d4833850591fa0e8a248c075041a124428287a489231dc447c906706fa0c3c1d484910be60c5c21a83af13f22eca2f9c075041a1c2438285f313f528060f183fd0ae527ee1be830f07521fd44fcc425120923e624888d18b1615ec23188c708c91dc601d837d061e01d410687090e0a0dac1ae824320ce41542ef842b07fa078c2b984250fe90df618783a9212d0c3e384870506fa0c3a347c28f02b50c3e03a88d10ee20c3c830868f0856419c1d19005000e01d41b5835d00b2091a187c30f0ee21a3c248842b20ce0c5a347c30f11a21dc45b784910d1e2f423b8c8d100ea083438487070e0a162c2c3836b06ba16a42d381870ee2038c1ee82430372419c82a85df08560ff40f188f915322c547ff8b2891f3038c5d18fff16951dc682a83fd11a223e485f87090e0e16a40c384910e0a1dc42ef81e313f627e454c85c3165527ee5d285c316cd1dc682a83fd0e0e1c242d4807511a223e40bc90bf20c21c144fd8b6716461dc450749fb8e0e1c242d488f9217e061c382877100ea08344fc9011039d27e654c8b168fd31c2438283fd04021792292c49117a216fc2928bf68faf1fa45da87d7175a129457049e58b16161c4fd49698b0615ec291450d8a1a2db2187c30f0a4a232c4b489030a1b035c5b2430f91960c3c03a820d0e121c142869067085641d42ee81e307fa27545bc85738b8615ca4eac1e300ea08347ec8f69167e2d844dcc18f02b222c680981729033402440c468f80ea083438487050be7170c39b8fbb0e2617ca286c30f0a1a23445bc450d861e25a4465807506d60d740e482470922301c34785830af6148c10687371ef21c4c45881d30a1a0b6c42a8b1292d30c3c5f688cb120614945b6490380ea0834282c5c30a09149624885830af61c6429288fb85fa1ef2465c49113e50c3e4b4830e8ae715cc1f7433991960ce2083cfa907e62f5c5d28107179d23e603a87090e060dac1ae824304821184301430f861e234646887bc86730ce430e88fa91a301d4384870512051a6e00d869a91971c2438387051196187434889dd13c2165446848cb8e0a244c4b9859511f21a4c46549738e0e1c14536869313a90c3e4b9859100ea0dac1ae89b9048e090c00f830e93771c1c3818a6f0c3a278a4dcd05507fa1c0c3848603085612445b585bf1f7526de1ca87a493470dac1ae82470486007c0c149919ee607324b9c9910d1a12442c1857b06ca0d7429189a3060225ca4d1c9910d1a0d941ae830112df1874382870312dd2646346849100ea1c1438185830af641d40ea852312e618744b749738e0a1c0c4db8a030d2628024b7c9bb0d2226e24b4c5c100ea0834282496597e20ebc5e3494d96f216f460349498e121c0c1b5835d0486090422d860292830ebc1c0493fa11a17a249ec5b90b1d24ce384870308a6180a486d01b072923f61b5835d0042009c124476d8c661db238cc0750e121c14481871891b316f41c041078fbe423425088d7020e0de246bc4a10931232600d83a4917b080402e81dc91631c243828f7b0f9a0fcc3e7846f0be522be7bd87cd03a611bc1f9484582b21d7c422875a8be717cc0e747f18e0a244c2f787f1127d17ce0f185f2914f04e405848a5809a032a44ac13920f6420c07548858f520de23f8c5ef0fe121967c8877890b70ff41d648538a0e1c243838703117921462f689689093210c40548459f523dec1f988418c3a07423a3c74708cd20a600980068d1f16ec3478bda8ff718cc41487fb176d202606b8b98873f0dac1b48809073e0e2a415c0d716f920a631a863317721b745db47fb96960da41ae82b921562df23f9c06705fa07823f8c69312c91fa63eb908517d11f5e25084a915d102ee05d893c8f83134c1d340bb8e121c0c05d89448eab2e340678ae88e732fac36e8bec8e6b0dac1b4836506ba23242be8b40817717b44a040758e121c142ef85dd0176021c03a902c8df70da41b288948bd317a42c746f796ee2dbc36e90bf0ff51ba65ad82a10e0e1c0c49984d30cd5)) (q (ReplayFast.packedGroup 6 0x2a345b0814b038a2ab4351852f01c9052e5ed801b0296043e55783a2811718dc7f6836906ba0ae42c5857b004a0e8c045889508cd01be0a384ff05d2042c10a806f00820ecc0a3859107520dac1b48bdb16c2163c7d4810f022a071421583ef02970ff43ce833c821f2a342c980570aa21be4351852f01ca2ab400581f902cd039639b900909c616641de87d51f9e05d4434833b021d01be1d9810b00de00841298ff9029501be0a380410b220dac1b481bf0d4614bc1d9859300ae154408580e50036094c0a5879d001a01bc29c414b808216441b58369037e16642c980750e12162c2c1842906262382072c6a30b26015c271859907521c2437c858b0af60dac065886d029611e43f687d5213621a401283a308ce179c37786eb06a219bc363408b8e121c0c1b5835d08c20904302405380ea0dac1b4836506ba2ffc59e81e716f101061d9859300ae051c2a884e30b32042c1d4859100ea1c2437c858b0af60dac1b48365004e0e8c02080530116071c10586a3030222cc2978315141221b40a5847904aa1fb42ba87d521361c4443486c7017e19bc04b86eb0bce119a045c05300820ecc1d48027074610ac0a384ff0216022c1068253042a03944f9425380ea1562072c7050e06039435b86350c6e0b6c3298f7d16ed03961d48aad07763eec42d8bb881170ecc1d480270746162c2bd843f08ce003c1d98027030a014c1d483a308560e940a384ff02161c14381846101161adc1b2835d20f60bfa045c02700ea1be45ff8bdb151a2de44a68c0704a6199c1388c0c80a701041d983a9004e0e8c2c8858b0af60dac1b48f690dc2119c0c08063038e001c0b081dc80830ecc1d4802707460e942c5857b00a63da4370846703020614031808b008203a4058408b8b16009c1d1857b1ed21d1a029c08b07520ecc01383a30e121c0c2c5857b01ca002402980c30c0a119a072c00901c9043e32a86ec81cb022c1d485930766009c36f83a3028e13fc085858b00a602ac204871481170ea41d980270dbe0e8c072818306460124022820d0dc20d941b580750416051c27f859302161c5438c810f01151c661b2836b00ea1c14381836906ba1adc5ff8b3d16f208543ab471586ca0dac03a820b0e121c14381836906ba0bfc35b8bff167a2de436281e712291b862c5857b1ed208c423340e587520ecc01380e507491b7e03a81a70016059c4ce816887670ecc31b852a8cf308744ac454f9596165c553452b821620b21d9c10b105a1c2438186350a9e0854295865317b20ecc7fd860307fa2aba329c66f138114ae2958bc88767162c2bd84630b26015c0a3855109c6042c38487050df22a2c5ec8bcb180a3f241d98ffb148a0ff429782930faa0cec43486ec8b2f00547fc455b801609e20a3c10b00ea051c2accbff0a9f01d431a863717f619bc5fe411586d60da408a4147842a0ea40a383fd120a0c4a294c4050e6e163c3898fa9039e0fcc198846f17650c4e0858313067b2f6c2028bb886270cf420286350c6e0c4c5da433d8c6a18dc5eb83138cde254a10ac5b513e5051e7de89f2822b0e8c00d90c682170ea403a87090b16160c2bd868d042a015c32285b3028e1a4c34886bd0d7e1aec0858115062610a42918a1e8627137c32d831310161f7424d833d097612647de8bce8a4b00841d1433d80ae1c2452c86530ed90c4e7de8bd6822b015c38487070b0615ec53489db0a52044408a8103112222ac19e855b02421c543a2410b828e085402b86910d1a1c243838597028e085402b86910d1a160c2bd836506ba042c08185290606244a085c3a9042a0ff40a38645120a16cc02b810b0ab20c4c02b854f17490c4e32283a9042a0ff40a3890500ae042c36f89530d7610143198bd6821719141d483fd028e241425c852509c611c435e86f90fda042c81283128a4b29fc2028a80897312e458143138b061a342bd82150c8a015c0a386910d7a1afc29187090242223a085c645028e1af427186f908e21e8c3a687d50b32174c1fe86bb042a015c348868d0752164438485830af60c4c29188c312261494085895311521b840994313909a1a342c1857b0ca219e416285230e120da41b288c3125642044c341478c8a16cc10a80570d1a1c2438387050df2160c2bd8a7309c6148c535861d0aa224842b889dd0206206c2ea85d708e214b40a3889302161c644564147828e0c4c3ff4719828a0cf438f47158e9a04ca364c7150ae9196e34689688c8b01d444d45978b0615ec2918a6886171a4434985bf00ea1c24381854f0e6e3de42158713115e074c4438bf8842b27cc1d485970b260c2c10a85930c8a1a44346836506ba0c0434685830af6148c4b946458d1a160c2bd836506ba0c0429189ba86fb2dd42488c02842b0df430786bb0b9a00ec2df86450c9a3014399858f150e3ea410a83eb804a0e8a10ac5bf0b1615ec215846707d6008434882150749193655790668c8b16fc322843f1ed2083431986c88c8b18cc601437d807616fc03a858b0af60df45fc850508ce00841d284bb0e662a1c2f984d317f917ce36e865a8a0b1414429439f88561414283437d80ea10fc7b4820d1f9e2d52185c9f30b7e164c34683a90b2201d438387050b16160c2bd836b06d21a8c1be81e30be6183c2e88a2b08520e7c185849b0a4629b4285873710163de45f387131022) (q (ReplayFast.packedGroup 6 0x16442c585870af61e9408483fd07120f7c833842b08ca016407a80c3179a023c0f18490821302b438487030c06010432285b5155d03d638487030c0a083408440ad8b1615ec231810b0116010432285b50062164438487070e0a1c0c37c8587002202b41ef84df0712126c1fe810f028e2a9c5448fbb085a10dc219815f025e283450586bb0b9e1b0448d80890102222c43982990e5e1cc454b8863204a1fdc375812301ea12fc2738732825f16442c5858707be2a242da801107120ff47dd842d0866057c21b8acb00b21c143378595180a085446e812f1ff1085635d863720d9057e38487070e0a1be402b8a07140a1aec360866f0cea233c375410f8b6a01d438487050f4a27245e38a0704e227c2056c03b00ea1c241b5835d021e02b43d289c9178e165c55e8247087a19e2056c029015a08542da8380815b101c20085b500ea1c2438387050df20dac1b2860f086a015c5218a450cee19d42e9863f0d8624944be8f790e66082c0af88f31efe23a481f8445049e0cec056855514fa1dda138c6bb08de1c6c836410f8b6a043c5e38fbb087a165c55e410f805216d40878fbb042b10dc2a7410f8b6a1e22085c0410c8a16d4085810f0b22162c2c3821507be2794020803b02162dd45e4808b0c8a16d438487050af60ff413884631806183c21a8a450ba602b4413903e84e300ec5ba8bc90e0a1c0c2f38f790e663dec3e68f7f070e2b3402c80c3011e078c1be81d10662162460542158216022c02086450b6a2da4087c10f1791051e307843513e1043e38487031f7610ac21a86031805022e02086450b6a042c018859100ea1c242c585870b0610a41ed808b176a10144f4860f0c9a300a045c58b0b0601d421485870b220f6c01d808b080a043c5b385b50e0a1c0c7bc85291ef613fc0e882db0c3a1adc19e410f8e121c140a3408b80ea1c24383870506d60d944f489ed13d6043c31f85951232022c4ba410b80ea226c085803b0b0e160c2bd836506ba18cc31a84d50f4e2de429183010e7506fe82f82508297101408741478ba2174c503410f8e121c144f485cf13d9042e0188041021616d401d87090e0a1c0c2c3857b06ca0d74319863509aa0c047bc87331ef61f347bf810f0c061814215820d1f760fcc0e985d10ba618744a58a60821f160c2bd85230b2201d42c58463116e043c3078435088a26544a5410f8af6161c26a810e821701042da803b00621c24381858b0b0e160c2bd836506ba18cc31a84d50a460c047bc8f7b039e083430284630216043e43d873b180d042e01d85910b16161c7bc8f7b039e083405683df06a502b603a836b06ca0834260820b0a963edc2be408b861e2352020c03b006201d45e98b6b0b6e0104215808b17b201d45e987090e06180c3998bd51006183c2cd80570cde1b745eb863517b5022e020842b00762dac03a8bd30b6e00c438487030b0615ec1b2835d0c6e180c3998bdb0602148c5ea88030e020ce2020c03100762dac5dd807517a616dc1c040318b2201d438487030b1615ec1d48041011600ec29580310c0a180c106842b08ca231c05580ad02162f4c2628bbb16d62d3c2db83b5153600344ef410b80ea1c1c2c3857b06d20d7431b810b09aa21fc15c867d1351042e2da803b0b0e15ec1b5836906ca0d7431b873300de13547b587a716c62ddc5a0877b02e1042603787a48063022c01d836b06ba01042c5857b08c600c44298243048e007c295859102123fe4262410990a6083401d80751eca1c243838705021215bc21a860f0f4a29cc7bc871b1ef6174c0e7410990a6083403a87090e0e290c307806f16e100c6045852b00760ea42c88075178e25945fc8bd516e62ecc1da85b5154e00341c483fd0c6e30147dd8031116a0054565408b8752042c045810900ea2ffc5ed85b5004a043a084c07517fe0ff4482833c820f009c1d2408b81161c243818605020e419c215820d06d60da41b2835d13f601bc4f941078116419c21586370c6a19142c887050e063da401281091fda0bf435b84ff022a0aec17085b5020e163a08ac1f9077104261b58369037e0714005802520e23fb2045c64507520da41ae81470212022c31a8637172e300c60287331ed62a1c08a8b5b00f20ae47f689af0fe608340b841158b1615ec01383a5074612ec2338825054220d2045c10917ce052c322814700820ea45b9808b004e217431b8c0481172dcc1b5835d0486022c08a8fbb19320ff44828fc48213052c322814700820ea41cf82150211094e0f389308213162c2bd850508ce0084307839f028e04247bc873311e6200c81f859d041a061c0c0827116a203541294271843218dc5bb425395ee326415d8fc4842b3de4479903f041a1fcc7f6414b8c8a051c02083a90b1615ec5ea860f073e14142338021074a12ec31b8f790e662f644798803150e40fc2ce865f041a061c0b78181169d051e2da85b117a904262c5857b06d60da41b2835d0c1e0e7c28284671ef21ccc01088f310062a1c1d2903f0b3a12ec10681870cbe06040b78b4f02122d0208ac7090e0610ac28383a30c12008401380e5931a2b2a045c5910e121c1c382896d12ce217c2e685cf022a10ac2b9406f8b861c1438187370b1e1c4c7d481d30b120fca020c10b00ea156402083b30b26015c0a3855102160ea42c886f906d60da410a806f0116) (ReplayFast.packedGroup 6 0x15ec01e8465007600dc4f9836b06d20d941ae810516820af402941059ff2038a073c03d008223445a9407180ea2fbc01b89f3080a3fe45d7403d808200f45a980e7020a01c40a5408b97e201d45f78b6f06d60d745638247043a022a0a5c07500822fbc01d8b6f13e61c242c585870b0610a41ed8baf080a01f42b98a1113ce08342f7896510ea3edc1284071820a039c03a804117de00ec5b7803713e61c24382836b06ca01c41058927124a17342b9820d09823fe41288bf0820b01045e189f30e121c0c18b84370c1208fc563407181ce00ec01b836b06ba01c42a58ff9020901c60098041178600ec5b7803713e6162c2c383df07120ff47fc8ac700e210dc106857281cf010401d8b6f006e0dac1ae81e305fe003c13c80e71ff201c4082d067048d039e2c5858707be01d40208bef13e6160c2148baf10ea052a01ec03b006e27cc38487070b16161c1b5836906ca0d742d485a7007a2d0402981b907ba039c7fc8b4d00ea2d5401d836b06ba09045598251086e26344c740e7807a2d3403a8b5506ba0da41b2836b00762d044f980e704822acc1288437131a022a073c03d13e61c1c38485a906ba0da41b2836b00762d0402981b90b16169c2c383dd006e3fe2029c07516aa1c2438385a7075216a40c3836b06d22c540de81e707b210cc5a5403da0ce00ec1b2836b00ea42fc10587090e0e169c1d485a9006e27cc0d0803d00a615bc073835103ce220c1e040e780a622d407180371ff22b2a029c7090e0e169c1d490bf007a27cc0d0803b06ca0dac03a820b0b52061c382805317f22cdc0f38925124e05642e683b880a727cc38487070b4e0ea4071803d034200ec1b58075006e15ec1ae8053178a0e543dc87cd07e60aec7fc81431616091c082839c80a7038c1b890bf0e0e1c242d481870076014c3dc875b01762ca40f3815881771c2438385a707520e52029c36506d601d410587050e063dec3e683ef07e6100427f80bb05b6187435b80530982073a05dc1d303a2093440281e7081500f64f981a100761e945b98435070100de4f9807506d60da41b2835d000a000401e80bb004a00ec02087a516e22d045b7801f217e00dc55a820b086e14a205dc025003a00f43d2803b0e0e1c2405d85a902da162c2bd84650e2e2ad41288670817700f4012803b00822dba01ec025003a00f2045c7090e0a03944ae403d811600f40f189f30b86072400080750e121c1c2c5857b06d60d74120846504a202640e787750ef23dfc7b58fa9017616a42d381870752102413885f701ca0e545e240e58ae617344ac40bb808227cc03a8bc3158e2fbc18b838712120fba045c1c906ca0dac03a803d0416078c4f9858b0b0e009c00c801f217e01045e183df158e2fbc21b8071041a15cc1fe8405075a2eba038c041178627cc563843700ea2fbc2c5858707be15ec232825117e20d4c04583ad10e900f601181bf0e121c1c038803c813f01d41744071804a00040b381c9003a0dac1ae8241037e01d42c5857b06d211941288099002e07140388bc5157a22d44c74071839200741b5835d048209442c5857b08ca27cc038863720ae20042634071803a07241b5835d0482094404c8071127621ec4008ffe80e3000404f8167030e01c204fc1bf0e121c1c01ec025008214bc01e82fe813307242be80e480e300741b58001000a01d42c5858306d2059c038801b019607140168429011d01c60008167039200741b5835d048227cc2e180750082094403881b9158e2fbc5e1809b121628fa038c1c9003a0dac1ae824104a2162c2bd84650002059c38487070e06160c1b48365038a169c1d4809f0176026433582a10c6e01c418085230e762f3204cc7090e0e169c1d481c906d60d74120825113e6170c03a8099054205d40388767178a2af41728bc6813307241b5835d048209444f98099043214aa05dc07516aa2acc45f8922813f161c1b5801d03920d74120857b09aa039c128858b0af611940e4800513e6160c1b2835d0c6e148c180811d013e1b1405d8aca8a5f1c24383836b06d20bfc0de85a88a571c24381825b16be2f2c7ff842b0c123f22204c17316b506fe00e8025039206fc0208001000a27cc03a840915962fe45f888b5006e14a6045808e8a0f0b9c7be45058856419a273c06112d5138e4ab85a889bf092c81f44c586d60da40049005038e1f1225fd06516150e7e1cf8a2488f31c1403e8a210d2614221c1c7090e0a0e0a219c405153110b602e808e8813162c2bd836b06ba119c12383c0877b002447643b987de3ea43af43b3926e056a1cfc7070e0a28ac2e7891e834301d42da81a117f10df653d8b6686a32cac21a8b28867b092c41f433b804e060a198c8490be50c56846837886271284528430f8e121c1c3828a2711c6165451542ff80ea1f945f742e997fa079c59d42e180d6077c1fc82db09fe1a92138c02b0e121c14428895c842b017c1fc415f80ae1734015414780ae00ac30789a4825f08341554123802a416a087c06b03bd042e0e4807500a60bac58581e715e902ee34e80ba8213017c20b83f681eb17442e789be815b263410e90bf16dd022e1fe85b51f7501063848703015a0104301404b886e19ca020c0f50116010432285b5006216442c5857b0856119402583fd0ce5012e02c80110b16161c025838881eb022c00880ad0082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18442f6895114260924057839b012e228450e8145026a136c364408b80fa179c384836b06ba287c04585ef0486253a03ec15f00f901be01890bf0b16160c03a803d005a10a4346857b06d60d9403780e50416148c020c7090e0a010448e892d0b9a24aa072c06f006200dc2c5858300ea00f4016842913e6196c0458405105603d2045c70900fa0e0c23c8a1f03aa17bc4a7406f806e162c2c18075007a00c401684290e121c1c2d383a913e61c1428580f5175a195c03e8691211a17a4513404183c61c243828f75070500de3838709006216a41b585a7007a0f4c1b48041037a191401689f30b7e00dc0378bb316463da41be406f806227cc0a586448083191401e8031005a1c2438385a7075227cc85f806f01ca022c020803113e6052e38487070b4e0ea42df8b4880831c1c38480310b52061c2d3803d005a27cc2df87050e062ed45a586bb00561ccc7e78f6b041a05d430486590caa0102045c06f006242fc322858b0b0601d401e802d08521c2438385a707a616a434689f30e0a161c2bd808b176a1aec29184b3175a142c5108a6b14da29342e88641125a201c4c4408b93e600c42c8803d005a1c2438385a70b52061c1d4858b0b0601d4214864500de1014045858b0b0601d401e8031005a10a438487070b4e0f4c34689f30e0a15ec55486bb0a462a842858a20811710142df86570f561eb439187cd006a00cc1f887090e0e1c14513808b145503962df8b491765022e16484e508f6097433d819d136a212a037c031217e191438387090b52061c01e89f30b7e01bc5ad86e9101d01be01e8031217e286c319858b0b0601d401684290d1a27cc382857b0a4601bc28580f517d601f439f8691133501be01e8031217e286c319858b0b0601d4016842913e601bc23c861f080a254c5a582a916f901be2c5858300ea00f4018802d08521c2438385a707a616a4346836b06ca0d741808303087e08e40ea80cb052e058c8274053832a05ca020c39b14c500c684a804100ea00c4029806f16e1014e018804113e616fc0378b6d0a1600f401b89f300a6126c7de83fd080a0e345b340318062160c346857b0a4627cc03a858b06d60da40088009001e03942628429038e142c34880f5061d01be01b806c808301044f9806f039213fc30e8511006216fc346803d006e0dac1b4808b1ef21ccc4058f7b0f9a200c3c281d303a208340f18011020a0ce44b781870796167c0e381c502d6061413f82a104fa052c2e884770d2a2e5a0a5c075097d022e2c5858300ea10a40e4806f09fe18744f985110d1a00dc045800f020a142483284b9161503d603a8bdf080a2eb2045c58b0b0601d421481c9008201bc30e89f30a2200c42df868d0e0a0dac1b4836504163de43998f7b100607440458187038e167c004810512de03d40269062820b00dc082408b8392010403784ff00621a3401b87090e0a0d941ae8339060a016c0039005098a273c34889c3140d01be34685830af6148c4f985bf1f7a010401b868d039227cc045803101ca04144899065034201bc30784050ba212445d9406f93e601d40a5806e834301d4381815f13b2052e1758b0a81cb1c24383836b06d24014004800f13fe27f40e3859511b5022e07281c90d1a00dc38287030022041448990650d8a27644eb85cd011504161b2835d20ca0c12072c9f30b7e3ef2045c9f300ea01bc038c2e7172901be2df8f790616407435240539fb6126425d83a708563eba020c9f30b7e1a3401e8037008210ac1d384bb20fa01c404583fd00220e3424d896917ba014c24c87db1ef64074037408ba0fa01d45f78fbf13e501c683e8037007a010421583a3075201d45f789f30b7e3eb45d7404180ea2fbc4f985bf006e01041f788df080a0aec5d7406f80ea2fbc0e4868d06ca0d7435281d10b9e0c044894053806e0bac15d8b0880831f344f985bf1ef100f638487030076010401e816d00a62dbc037820d029501be020806f00a62fdc01d8b6f007a05b44f9858b0af60dac1ae807108c6090c18b87d280e3010402989f300762dbc2e18f730082014c4f9803b16de170c7d289f3008200ec0298b6f00de2fdc04580710d29014e04580e500a63fb2072c03b06ca0dac03a820b007a05b438487070b16160c1b480e50b52169c0de83d908520ef2072c0e500760d941b5807504160104384870316de0bfc082842b0c120c5a082c03d008201d45f7803b16de05b44f987090e0604140a5c60501350416485857281cb01bc01e816d008200ec4f9836b06ba083412180e5020a2dbc17f849117ed041603a87090e0e16a47ff8187178a1e945948bcd0b6a079c42240e5807a05b41b5803b06ba1414121406f807a01044f987090e06022c08280e520ce1814106842b02da01d4384870706d60da403785a90b4e3ffc0de8bc50f4a2ca41ec81e7174610142b9406f807601bc5b740e5811600f47f6816d0076162c2bd836b06ba118c121877c811700f40b6803b13e6162c2bd846520ce022c0a580e50f4a19c455a40e5807605b41b5835d048201d4384870501323ffc4ac895d178a173c072414b93e617dc45a8aca811700ec01e816d06d60d74120858b0af6119402089f300ea2dbc5f783170136263c04541059fda018401b80e7801e001a029c061006e1c24383858b0b0e16a42d381b910520f7201ec0e70b16) (ReplayFast.packedGroup 6 0x42fc105906708b61c1c2d385a9037e24cc0718037021601a420b8011011d015e38487070082169c1d4803100761c0c0158605129242fc41680370d2e0834833842b1266073c3ba8f7f00ae0e5459440578e121c0c0158605105a00dc34b8031007625243838041011616a2020c037105a0b9c0208697006200ec3848703005618144a4820d20ce10ac4998b9317021ccc7bc8f7f1ef60e540e783b503c6079c54a855b163901064168037007601d403840378e121c0c0158605041a00c4833842b126600ec41680750e0e00dc2d383a900822dc45e285c103a6258c1ca4041905a16cc3848707006e169c1d487030056181410687331ef23dfc7bd81d3006200ac833842b126626da01bc0310056419c2158933007620b401b85b300822dbc3d287331efe0e541d487f5076a2a4c00680a6808300dc41685b30e121c0c0158605041a3df201bc7090e0600ac302820d007620b403a8b710b823df2015c041113203d405d802b00ae00ec416803100ea1c0c1b58365026e00dc03e860f0b9e04d403780ad041624a41fa819c815b057c319803b105a1bdc85f821905ce2d1a037c82d00ea23d4020803b017600ac02b80371ef2407409a86bd0d7e173c307807d06ca0d74180870306d6245c353820b0102022428780ad10e201bc444413788de04d6416807511ea3de47bd80370176015c01585cf06ca0d7401d804106d60da4480882d00ea23d40e74037806e010207ac03b06ca0d74180882d017600ac07a805700ea23d401d87090e0e04d45fd8b750b9e051c2d481871ef21cdc7bd8761039e08645ae90bf02b22ce209ac82d017600ac07a813500ea00ec35d807180e22dc207ac07501ea2fe209ac0bb0056015c01d882d00ea1c0c1b5836506ba04d45fd8b750b9e051c48b820b217e090c5ae8219128904d638387030176278c01585870b0618f425b89ca817701d405d8145172902ee02081350c6620b405d81630d76202205dc1350292010438487070bda183c05d813702c2057c2d385e9075206f205dc149026a18cc416807511ea00ec34986bb01762dd20dec4bb20360e4c06b84d31701058e0b18031007604dc3628069029220b403a88f51ef2203447985d50bf206e61fe842b07ed058e01d8137105a0524020807511ea0dac1b4836506ba17bc7bc880d02c6175a0b0c031007604dc3628069105a0524020807511ea0dac1b4836506ba05840af860f1ef2203447985d50bae0ff41fb842b207e058e0e5890082c31c1c018803b026e1b14034882d0c3a05241b2835d06021c242c5857b06d60da42d485a70372090c0b187f107ea41fc0de81cd08d21cd481c81611199073609c898120f506e63e3813482bf00ec83c4137905a052437286e306ca0d7401d813506021c24382836b13ba17bc2f68943138e090c123816d012e02bc44f82b70e0a1c1c4f0865113260afc15681370ea61e320a4cb97028b035c02041358082094441640bb8b9e17bc4c84041826a20b403a803b00621c24382836b06ca0d745b68bdf17ce09343198be906022e3435d82e7120e27742f484ff0bde17b4020901b0a6e250c5ee824708aa02ec5e041358056015c416807511ea00ec381836b06ca0d7409a8b6d17be173c1808b8d05ce245c39b820b0e2642fc7b181cc826b2f74020805681eb1aec601404180ea01045ef403b80ea226c3aa80d70eaa05144168075007604d447a80310e121c1c5cb8b47029218cc5cc86bb1ef2203480e80f50b4e2e4c30785d70baa078c1fe82e081eb2e6409a8b970e121c142c38583075203d454a83d307962e4c2598b7d0c1e0c4a07ac135172e1ccc7b5815f1726065407a415f80562e6409a8b970e121c1c38285870b0616a4016818709662df40b984a10bde29420a4c03b026a2e5c0a2882d00ea23d438487070c722e6c36e815f0ed6169c01685710752204c3fd41458076009c018806b000e191409a882d00ea1c2438285870b060da41b282710ca218cc008800f210612cc14e87d706da052483781450371052638487070e0a1be435d802b1306294452a88810dca183c30982c50292139433d884f12e20a341428b1c84e318e401d8027006201ac003827100221bea138c03b004e00c403580e684a3035c44c86dd1735093639c8be6837f162c1b588a48373161c2c184b70e121c0c5da87d706f6261449f897e8343092c2fd419d8e061874349892e82f7423441d41798c96424c41e4163900a09c20a5c86106f104d64998030811705e40bd8a0e807b10ac1ca4031807a00c45798031007a03445f6403d807a022c03a858b0b0623da045c03d0022161c2c184b5001e19144f987090e0a022c14b87d7026a10145708bb516fa0a2c0a2c97f0b9a260a09ac7070e0a286450b908712ed04863848707073d00f67f6882300790416479881481eb1ccc401847681cb0bf40ef408b86d20d9431a829e80df048414c8a970e9501063078be6806f01d43f040318c8a00dc2f3858b0b0601d401e8031005a10a438487070b4e0f4c1b583690b521a344f9857b06ba01f403781bd0116003c29180f50a1601040fc8243020a1fc2045c06f006e162c2c18075007a00c401684290d1a15ec07285230115039603780370b16160c03a803d006200b4214807d0dca1b8c2f387090e0e169c4f987050df20dac1ae85030a221a445138a2b0bde)) (q (ReplayFast.packedGroup 6 0xe52259c5b10ae112460048f8c88f304842af83f888df0d5c17c834301e910fe1e485aa886708cc303415382a605340108455016510be35d84a9051e192a214c18d1162211a20fd01302b1102e7cb8fc306f2037c0ad4409859e060a165c2d30596060a1dcc3bb0cde0de41dc85a08803003c103816a87e30f4c00d83a286c716ec1b143df89d613521eec01701e10f6e27884e907490f062a085268773423440b43ad80ca11541fb439f85921f44317439d8c621f44823439b84ca05f416482e08727007c518438788b60fda1c1c4ed0d110df601182b303090dbe24680ca86db120c2af846886d712043154369801e1074103808e86cb0f841d241d783ae0d761ae843d08863b121aecedb086e3b320eac1f103a90d460ef81e103ee07c4183c22f0081075e6778ce5086a339a0d4c1a9000600140b381d7060d07560fb81a903aa0c1c0bf8001067e05a4165804083f307e41a84353890205f40ee81f103f6411a1a8c1dd03be02b408a4343869e0d143504339869e09fa07ac0f50d6d0c962b3832186961bca18dc567068a1bca18bc013071a0fe41d684f10abe14ec23f805686270a643db82ff87460e9c03ac55d00e9045600781f9022a0b9417f816a861f08340ee4305800a00040ef81dd02ce05ac17a831906090bfe18c82fe86170bf408d430586820bfe130804085eb05ac169816685d30eec1bb42e583f2003c08a82d302d50b8601383a28593122c317429f8016069c14f42c5803e08fc0c242bd9d920ec475c42ad8a86015a14fc167064205a214dc027074d058e0fb836106ae076c0ef800300c605ac0b38249064a06a40b1429980d60fda14bc5670de90a161d8837684ff159c217427d85aa03aa0e6c0630462007c0e6803884f3078418d81dc84e3088c137826b04d3060400281dc84b708cc0ee42538366127203ac4eb00e9094621e83f2849b019c17e811c848708cc3f941bf804e06fa108c1ff04170bcc0ef41bf830206fc0f0409184021ef4048831d022204aa0fac413078e015a0f5c06b004e1a840e6c181037f077419f82cd0379050e0f081bd03b9044e11981bf02860d0c08981dd004606140c082af0379050e11981bf02c207841a48142837f15a42b5860a8287019c0a141bd84ce0c6c020415189520de2028c15302a2006400581a700a1067e0a9814d046202c20cec5450dad05f624085ff04ca18ba0b8c3af0b3e0e5480d881682c7178c2ef84870c5d058611981e1000a06120afc56300ad053e302860b14e206020a4c0011efe1c8c7b58397006a05d425d80f3054203ba0a3c40507dd051612b861a826f15941a586690de504d62db81ce824310541fb410b89d613e407740f58c6a1b62071c0250f8102ee11988bc815b01740ee834103bd027e310809b069e180a04dc6210c0d024e049808d04d2032a04cc427011718842f0407d83620ac40c1402b8056053a03cc02b05e901d6015819e80e300ac81d406f8056413202bc02b0b190106015836e806f130c1c9403183ea0772016c02b03ba06040c281f5059a0dba015c755005618d44048645008200ac01b8635006201d438487070e0a161c2c1836b06d20d94016820b0536015c037866f00e22cdc3078931131629cc2e986430242293c20b84b280e301c402b806f0cde0da401580370c6a0d94016829b06d601d410586450a1a1c1c0f38289122101c602b806f0cde00dc1b2836b00ea00b41058645008214343848707172e2c74307825280df00b401b850d0c8a16dc2b88fc30e121c1c4de8b1d1726079c51c85a880af0da401580370c6a0d94016829b06d601d410586370a1a19142db85711f8601043848707180a2e6c04f8b3b02ae0a240c3890f0b52183c5fa402d8eaa00ac31b836906ba00b415c90bf212a26b43aa86450082015c307889880af1d5401682a1006e143432285b7005618dc3998a87104a130c25d866f06d20d7415c80231006166c1d483a503d500b601b850d0c8a16dc399880300821c24383802d00ae01bc33780710c1e08444b38187134501c63aa8041113101be3aa802b0c6e26b202bc041006e14340158637041a015c6028071043a061400f8ace80af083402b80230309015e02080370a1a00c4015809900ca015c22a817c80af1d5401b850d0c8a16dc01586370e662a1c02085870af6135437e84c30f3220943078078805b00dc28686450b6e00ac31b87331efe0104384870700de015c04c809b0b4e0ea4038807d16b611bc0168b4d12760e4a016c0410eaa00dc28686450b6e00c43998f7f01321c2438385a7075201c403e8b5b08de01942c787df005a11547e283fb134213fc46b407d806201940208755006e143401589ab0432185c1fd8455178d01c602080370a1a00ac31b874880af01bc32280370a1a16dc01586370e121c1c02b8b5f09c62fd2037c755217e428202bc031005600dc31b87550b0e15ec4a4825b09aa42843aa80370a1a19142db858f211a1ccc7b587090e0e16a42d3802d030e0ea447f8b7d02e22d2a020c75500ea1f8401b850d0b6e00dc3aa803100563de47bd87090e061814106850d0e0a074c16d86b70a423fc201bc36b06d20d941ae803700823fcc20f404181ae00dc7ef403b8cb217ea01bc02b0e8200c2015c36b06d20d941ae803b13f6015c01d836506d601d401887090e0600ac30289490082) (ReplayFast.packedGroup 6 0x17042dc8e948edb39142dc8e428ed7387c2dc8e1c8ecf16ec2df8f028ebb07fc3adc2f103bd1d5e13680ca87c312341f047558b8616ec73c47538c4216aa148c18705211d362e18e548e9710742f147498b76170c751474784021d1620e85e082d316e40b4404d809a188438a4743841a026a357c6af0bc51d0671a85b91c651cfe39f8ea90b723a8a39fc5c10b7a3d6a39dc73b1d3216fc754473b8b82170c7a147398a7e177239ace9d0b723a6a398c7310b7e16ec7af47319e8e16e47a2472f8b7216fc6bf471f985216fc611471d843a074a38dc44708a2015c20c851707f11c661fe85e08e2f34f42df8d34898b13140ac450d83c608344dc43ad8b623d2214fc3cf0d0a169a03ac3a300ea0e9a0d3c28909c905a640588430a190146028816882a708cc0df407582a6115403a83ac824f049c0494169853e152c0d3855b030605a412f83470596010238ac461047e181a388c231037d0a2e1458e188e13134c4af47078b6e2712382c34f0c020a5a31fc2af0c7d1c0e3398f568e0316c47ad465f8b6240fa210c4210cbd117e2e1845f0d451bfe0f381ce8ad716c42b546fd8b761cda37dc4a91a8d1be620285b50bf912fe25f84768dc316d4370445f880a17f2227c45f089e015a2fed08d1f5217f41bb46f78a42142237ac5bb0b1d1bbe29083f8861f063c18746ed8b6e39c2375c5b50b6e3512348c6110a3614542c6441f8b6e16c46a540b7831e086420f404d92be118411f82c50726013434880b6809b257c230823f058a0e4c05b804d074518461fd861107f11ba622a8153062515ae307856a8dcb0be40f046e3885602e2370c5b11cb100f601e8fb68dbf16cc6c0437989520de236bc42b0e391a963b18fc30d49107e20f87708d930adc50746c5864e077a361c4a309423532360c2330ab11afe81483948d7b16dc0e8417989520a3c0bc463189520a3c31846bb8a420fea352c28702b50a161d882848d47079c4f744a7872a06e4253469d8b6216cc7924697850e1392187c159061e1dc234ac2871f091a4e0c282cd03011a46136868888d711ac77b85bd1ced11ae2d885b71cf10dd6250828906e90a1623582848d1306040c282cd038d19f670181951bc916760cc859c8cf716c469c45d987620e52262c4c50bb119e62518287111919a6523866906ed05461d881508cef376c5428c328ceb16c42de8ea08ad717e42b587708ce716cc2dc8f528ce319c479a85bd1d2519c62d885b71d2919a62e8859e8ccf08cc0c241f383e6077a330c3fd11d5197e21380568cb70ea421582e08caf02fc2cf458d80be163402b844707ed1846228858c8177107405d84bc82970eec0a5459b8f5215ea2cbc5971a0e170466d414b8332052a217c3af0b8222120bdc17b085d02ee2af80bb0c22160423444c5901a1d6a1bac59b06ea131232ac5bd0e6d1636208858c8ca71d841068a3302b51936358831f0dad19262d884050f11057e1fd84c102bd09f601182af04fa060a322c019030518fe0d781828c7b006409846318b66166a047c08d064e023a317c5b10b1d18ae15b81828c3f098c06546098c1232b41438cf084170174105461d869e1bd230dc23304f1184e1048203008118462af80bb0122120c234460985120a3c650459999ce170c66a43799f863e5c3fe815b06f2166432445fb846606022fbc5b50f52292a17fc45307f60bfc1fb45f584321dc22f9c3b106f117be10c8cdc8bdb00941e784c9074917a60c681748baf14ec2a183f88bab170c1f940f381e600d22e9c20d1179173e1bc90b50c2d083e1d7820e8b9b08340b945cb831a211c0b9830f83c60c3a1e9c01b07a60e922e4c4d30b8f00941d2459d82b619042d041798b3605e4262c37b0f661ebc3b08811098a05720bcc5cb0b8e05e22cdc80b0e6e23ac40887610c96174c0ae4495880a165424a8fbc8b2f16fc2e18ce086eb172c2e3815d06ea20443ae45958b6a10144754593875e2212272c2e703ce3f94272459181a23282105c1fd0415163620d805680eb01d41fd458b8af2149a2c4c5550bc9161e0f9822703b914a62e180e089bf16c426f43318b720cc2281c5b5193100ae02d802a862f09540f6409180ba024208ac341022907d61e281f4837f06fc191425d862e0fda050c5b5014101ce37f8072823f11f408f40bf84ba02fa23cc41508f111ee0048bb0828f16d40a341eb83d60c8a1b4c47b0a51070e00f85028383070c1b381c0860b07ec18241cd80be0da20cfc1cd05890536031819e8227053408945838466182a1f7c5c307dd1566011855889c7018c271415380ca054a072c06701c915f601187928af70eec1bc4307830606140d281a3060d15d603583f88adf18842d4411f88fe0e2205fc47b017e047c294456b91e61d9a2acc2b70309155629f86d68aa3097c120454f801e081c0b3453983f6076a13fc27f0d6d14de2de85f48a5f188429586a90bb90cf62dc833c8a571884302452984ba186a286c6dd0cc1142602f841d07f10bbe26182ee84ff18dc13f45058046060a1edc3db00ad0d9626383648a0708c40c044b1843a16f42fc44af895e12c402b44f1882a0fe2272c5b712c1138e11c81e089b70adc16244c7874a11fc1d344c58b92192a260c3f908fa0fea25fc8030eb112e61e588c8896b000c83442358b7a163a112c235044a01021f3c37707ce))) (q (q (ReplayFast.packedGroup 6 0x1e741f884e90a86158c41280568c3f10dc1ca417d917a1d1c0be84bc815702ac30f421b8cde086a229c45306250bd603381fb1002077c0ee816b05ea098442445a18f4a1fca039c03500e6168230cc3b50c32291a286c0e50a1a1fca443c18f04ef1ccc2b88f6b1f8609dc0ba488381a6035c440c0cf1a391f9608583648fb30df4159834d0fc916be2d783af0fb116be56a8dce87430e842d7427784ee056a43fc18d055242440ad487b851235ca43bc06703be077443ac2f705e2216a381c0cf01ae35b2380c4370a05012e202804a8deb10d448686f48ce719cc380870290e716cc6c245c78bda16321e8c4c907a2171a438c3bb033226ca437c0cf01ae34a2436c3fd0ddd21a680d908d072a06e60dc837690cf01a4290830a808f011c6c548659eb20a247124863843a3df2430c0cf01ae35e242fc0d71b09217606780d71acd216e111804090b3033c06b8d82813b05cc04e803286df098c1b7431986320cfc18148538b0a13b4083846886af0d5c1b0824690a30d3c37947f78fee3f5c21f800105ae2e445a2484f871a239c1c2484d89d6015a0dec33f0379212e18f804089f70b5c02044b587ae0e2a07bd08901ed113e02b844f099e0e9a242c4b520f50c9e2428056811b002402c83bd064e023216cc4fb05b21a2a3e2ccd10f8a38ba424c31906820102422c0d701aa36d2420c06702a520fe3108602907b048427880710ff512fe0cc84bf15091e2e20b825c8db71b2c30b46a782ee3db43c541d38d4e074c36d820d0c1520ee27b847f00ad19f633e818d033238fa417cc2101a231a215ec2bd076a0eec759457383ce15ca352c6a502e911362268056817f085c10c80be905b26c40ae482b94b63802414c4a11dd91bee37d8e83094a3502361c6c31d1520260678d888feb1fd4143828f1de51fd66c782891ab51c1606b8e5e8d8b1fd46f941138466053408981e103ba06041be827d0379187600e813901d9162e00e88088a9334e40678e40808f0adc269804686570bc42c540478536041c01381850676001c023832b06ca169431b87050cd50cae2bc84f70c6e19ac300861c835f16e421e86c507e506ae0d581af008104ae2a4832b0255209e4138c71051e3082413c289050e309a412c47d07aa0e2240ac50b1f5d1eee06b8e7087d320743da87bb1efe3e5c3ee873306f60fa446b4813a00e05ca3fac0d11a451e963fa87a4855b1fd4156415f8fea057a3f0c7f50fc11f5e3fa87d687b71fd41ed44398fea10e22c6c7f50b1910863fa842082a71fd40a9471b8fea1c6a0fcc7f503f1113e3fa844e8d231fd434847a78fea1e9a309c7f50c2512be3fa84ae860f1fd418343518fea0d42182c7f5060908963fa822483ab1fd40ea41438fea050a0dec7f5037904563fa811483eb1fd40fa43138fea0c4a0f5c7f503d506fe3fa81be84bb1fd412e402d8fea00b203cc7f500f101c63fa807080af1fd402b40418fea010217fc40d05fe000c1fb42ff878a10341c442c9882a0014000812120720e22135c7f5082a0e341c2800300020f241e383c508f20bfc27880570a7e17742f1826b059120360328478901304e446082cf81da0b3c0804807882a04840018388870f01941c3480585b623c2400c1fb02cd1ffe2da87308ffb06340ad47818f02405a3fac7f51716034456d47fb882a0e223fac0d70fe91fde1e4838a8feb033c57347f1843a0cf23c5c5c3039d1e067b68b7e8c2b16f430a464190ca073a2f5c21702e511ce2a184b68873060c0c2834d00810afe27b88768307060c1308184852b06ac114849c84af005c0754171801205c20dac1f1036a059a0b8c01700d903ee0c783af087205c43f883950e7a11cc3da87bf1efe3f0c3fc900902b616840ba8173061a0afc320827701b20a543c589b501f617ac39941ed84ae1e044da81ed043203ea3f8c4390ba205c23f6c23d06f9141615b85048fd3063480a47a5846e1e92302c2710c090f6e1ed84688fcb008c07547e180d60d421d0c4810bfe0e82362c7cb0ede20fa2c5c0670d8a045a134c53b0b1612da0d1c1a303e2088c134440b8e42063420580348fbf11745514093811a120c05480928fb70094264810101d51f5e29d84e90aba015a156c38b071213a415643e7875e0f9a3e8c3cd0fa2169a3e9c0d71c5d1f3e06b8e2a8f8f3a2410f8e2c8f8b085c10e8e608df7128437d47c184be18423aec219201619522c6c05b0b191c6e034871a8073018c01c40518032014231fc0170c7d09662e0825883e701740f9458780ba161a377c0690ddd1aee03486ba833f019c3ae414d833e007c0a640558012030c00a80548f73083405147af883a02442844611823a0d34124458d8b1a147430847ad814a13fc16d812d02391ea627f811c8b1b184428b858c8f4f017c17f435386a618123d2c22700810e76137839c8e23009c0a680630e2119160d9864483f301740fc407580ca115401080748f3311544a346e980421ba2366c6cd0bc51e4e31085a68f1f08042f1478d8d9a177a148cf7f1ed60e5414881728073053411880390386077417c81b10379129e1d7830f2036423425346b98d72078c2f147898b6e16f479a462d856a08ec0c245ad8b5a09bc3164315875e0c5418740bb81761422187c75f0ed20c3a3c2c7851e4e170c74b47858b8216fc747477b8ef63ce42de8e968ef7) (ReplayFast.packedGroup 6 0xf2c09b8181059a180a190c52b0642026a079c0ef030e03ca40cc1e3011520262618a78857f1d4c15f856e8feb1fd46eb4807879217223fac0d11a351f161d882548f17110c32947818af623bc029474f87522212329c5b9067a194c39b438b87760e2a398c2b70c891c6e3c9883f0cda20e2025c3af00951b1e21e85028c1f16dc58745ef81ae20222eac55d109915d60678d228aab03446b1455385ce1fd229ecdb5019a355a28ace3d01aa368a190c567064113b63268fe31509139e6258c89031e310a078c4d301e11026224840889171204245880686533f3427885e106521552266c5e70f8a087c2f744b78022017c41e42cf859e03c225ac01d09cd048e00681228717183c1c544ad801a266220ccb4505fe000425a4413802228521e2c00f14290e0e2c0858507050cde0f383368717014c40c87f6870712dc1e2838b070a000423e84ac85ff0f242d6415f85fe13b402b855d0ac613340af8383000a0f92206c41308190a6614c85150ae9103e034840f00d21c6c1fb440f8832103c29e815e865f0194363432b8c5e110c4864309896218342f042ed8fe60cac42d41338b86085c3538b7f0f0227441848769065e3ea42ea83ef0aa614b409980db0e9e035c17643a5898e1cc41d2466598ea16cc63645458a8a1e2c3fd81991c950c863328320911703346c64889819a362a43ec0d310f703346ac439d8b460e7243cc8531eae170475048538b6616dc754484b8832103c02b47a7804a1e9a424cd67019e3ada412c7a11d0503de07b8826902b034406b80d51a2d20360688d5c8fff13d462247fb831a1e2a3fbc1950b3d0fae3fb8e72864f0fac82e84cf064d19ae33580d70fef034c6d747a181ae39b2398c3cf00ad173e2e78d8c8c3316dc39b45cf819e3bb2225c683037615ba046c0c301190f6e1d78868871b019420a83db09e20e34822844b096d11ce1c58473071113ee13384fa8a4b130c40e41a18b7606821d6c5250e6216cc1d6459d8ace1bca23ac56301650ee63fc8fc3077606642ce83b8874f133c2af905c86ff06641dc4333831e085c7e742c386fe2bba12ac4a10b9d00c6018804083db0eec0cc8fcf0e6e1ccc2c787270ec24024401908d006600d4423895b0b3e0ba412a847505860c340f683330f410c9607d8618826f04dc19283a68feb170443c47e783ce16dc44e47e3876223fa3edc75f0ed2172a004c00914291f1e1a0884a8f37012412b46ff8136022c21586fe8e3b10741c3449d83561272386cfd116fd130626083f90832015a37fc3fd07dd102622b805685ab0b5420446e986ae1a22361c359038d18fe31f80408d6f10ac10684de8b5b16b42d346818d6e1a0466746b78f8e085c10e8e4c8c7718d43614625851213822e8c0250fb603c225cc6250b510c5e2e88316844b01640f0820b04490fc615b89f68797009c00684b9079618ec1f883a28c77047c25644e18332056a1f4c4a107d1113e010844e894b18ec25240df89c2037a351c4f710a50d3e0fb834e8a0f170428340bd804202f2049c005012519362db86fe809b007c02646058b7a1c72292c3e30ffd0b361118604814f004405341b5801606d201cc01f007101460058050837b0b340de439b88c21492196c53f0c990b062db86a2851b088c018426383621a1c2d4424f873606020e8c1e70ebe1de40ac815d03a204d4160824f05120a34196879a815b091413180ad0491180e0e381c1059a0c8a2b2c5630aca180a247c48108cd122624784888d0333ec10c8cd68c83170c32044a58f0612942548eb689eb035c625428b89ea03ba03fc28b1d9e01fc6fe428b85160a1c43d428b8516349a335ce7301aa36b2315cd291b06066461245a59b6e150e06b80d11a2d14f629e855d00ad14ce29985428a8b1e2c63c818f188d14562af8515088e015a29dc44311890a5e2e480e309a6009415b85590c5603c42d2834d0cd6180414b42b1856a0ac4020445380123e8a1edc41520921fea164c5b10b72364a135c6e900d60b2417f84f108f2048413584530a760f6a279c05f001e153c43e81cc822b1ef408a88bc85f30be40204381876a0e0225ac4f30969020611c806303ba020405a4337842e1c3419b41fd86be07f443b4181804e060214bc0e309a618dc14b866a853f0f242d3829f0d0213cc3fb44ab83be1adc2a28a22890f0f2424340f783321fd206fc0df058612ac07b87e68f3b035c3c147918da601023c5cc3f1c1e06546f346fb831a063c62c46c38df61b0c75247839ab235842508d528ea334a46c482891ab113ae285870e895f13ac2768792881b103402b40cb819602ac13682aa85ff111c17f444b901a0194257844b02411d1e25090b886ab16c41aa46d7819e307a246c47f091a02ca363c44b07ed121e1d283a3104a0fc2156c487055918b62df881488bb017c3c5444d803a3fe21a5c45d089902ae24180aa847b007c316423b84760df20a7c23d029e0d2c0c2417f834a0ac40bf404b8b6a012a244c4890bc107be25e841d040e073422d81ef0bc1132e07584cb02011a463be86d7118119be02d811c84a316143c1422d8b760942062c05902720314092c04100f20492062c059045a031406e42ed8f220bb2060c0c10ea204ca2a1c6c70fc612aa29ac05f0d210d3e0f88041068a0d3c0f044e989ee1a2a1f8c56305590f4e00683d30a6a)) (q (ReplayFast.packedGroup 6 0x31ba273c16d0b760cd473e806705fa1fcc072825f09ce0b8a184c3091dce16ec10f8ec7161a016c34d8c6889cf13fc308430989ce170c10b83091d9a2c3425c8c6e861310f42e185370dce3de40f183fd11e60c22273c8fb112d137636585248973006c098436783ce1c2a130c3d71da90906310855104821e341308367097213a43a944cd8a56026c29786f108fa119224dc0711daa01c41ebc0d11aad0e2e31b8d62807700ec3e5437b903235b21bac3d31d8d0b5e3d286e5008109461c787530f26061c16b868b04a205ca1b5c4371efe0dac1d4861e86d70e3c3a987930c420b5c345829104a309443a1403b843e10dc7bf8f6b0ede207401d8fca866f16d441c4311819a35e2177c5bb161909ce0b6818d09cd092606b8c66814f1d4c27d8792810f035432c408587ae029a038c08700e2021409ac0cf1a51021e03880851c0101c603880ff010d03d62488c56810f220c03880ff010d01c6135808502da01c465a86bb0dde1bdc07a842b07fa105c6858cdd19f216dc09a8d01050a11ec60a413582da1e9c686875d099a2c3460a4071810a09ac038816d04921bbc37b80f5082e09cc78c8e8303ce085c09a87731f861a546b34273810a09ac12486f700e209cc06784191b0909ce37783fd0d7610ac0b680f50dee09cc748828508f6315a139c16d0f4e1d747518c57099a19d43f483cb051218cc7524249910601c6674824900e21bbc20b8eb680e301c46e242498492085c3468db70dde1bdc1fe8ee50b6e079c32687790ee642347e1881b06f60ddc0ae85db01b2137418886430a6509260b68db701ea39ca122c1c11ce507ce0678d6c8383033c6a3408784d636dc042c8150dde148404281c1010e205437784170d7610ac0b680f503e637bc6618dfb042e0bbc31b8e1283e720540e080870dde0ff435d842b08f6035c45241c1902a1bbc290808502da205407a80870dde105c37b847b0382382c6f78cc31c2230fc38682170b6e1fec7e741c181ae070440a847b010e1bdc6608e051bfa30f410b87a70e1a381c1c58e028383205423d816d01ea021c37b8df1197e2254386821f0c4d021e40a86ef0a42021c042816d01ea1bbc20b86f708f607043d080d719c6318c75d818d066d070637783fd0d7610ac14281c10d7610ac37783fd01ae0a14609841918d907066298c5b06ea18d462f4087902a021c07fc6ef0a42021683d8085090903d6377841b0a421bdc35d820b05fa1fcc23781f301ea18041244087902a1bbc20b85210dee05b423d88671156070404386b10a8a1e9c29a84c9048a1a0445c84971175021e27e88ab10ce11ec37783fd0a421bdc35d805f02da15ac3d3853510460094264824506d6021c03d808504e6046c03c80ff01de0a84168849b0f5642347b58b7f0bd208d460b456b9152035c6728ecb1d92085c27644fd9156219c23d86ef082e0ff435d842b0a421bdc02f816d0cf21bec3d3853510460094264824506d6021c03d808504e6046c03c80ff01de0a8416881750ed2423424d8e851d0e3a24340856a89370ddc1bd83a9093613f2455c86708f61bbc20b83fd0dee1c3433c870d1152063406b8ce5066e3b2a454c0d718c919e623d8e8118aa39bc0c686791a85219e377886701120392452c285187922860c6865c81030074040489f81ae3b3244ec0d71cdd204e0c688129137034406b8d3e82bf0a6431a815e913316f46de489781a234fa040c45b01020e1a14cc51b053122566f887a71bf1224e1d888688c4f37d461d838b1bed0a6620682988c1f189c23440bf817e00ca2c2c3db0ebd10660f3860e813b06342ec83b101390bfe06a887a84d7035443e415f8b0a15fc3d3826b05fe057c20c4891842e1932358ce8119ee3c34787818f066f16dc19b43898a1210743de82010d62178a038c011082e042410a80710711223e10c85bd1f9d20d6006883c8a37114428d87b687973a9c1e58c568f0f16f410c8b0c8ebb006c004470d8bda14d237ac0cf194d19660668d6c85c710d417146579866124465a45f1926e1a3a2cec05d0f0d10ce2e1858f203615c43fc8fc30e4206641da8a8500661bd430f8656872300347c741a1843210d43ae858f0342406c32c85f0866b1b2c1c8432185521c3218dc33501b509c61b082670606076a118c02304661fb43448271059a16742194137804e04dc333416184660c8404d852b063605820e1c1c3106a08c403182af0566050a213c027053e064424383e50902000c2b1815308cd0ede0f3842681e3156415b802301c603c42b483b68f8f1f1c364c6210bbd0b0e1618a46884f008c36441ad803e08a40d64327884e0c9a38ac43d0c590e76013839b0e2a0e741c9488d8ac61e4c23348819efe1762016c0230462018c1be82790059216e21583a90e3521363b0845f8e261c1a1a5c02708bd02660458099064f0d2c19347978b6a1e5a312c9370c491bf63b086fc887f16ec21f47fd9f861ff235ec7130d7917d62498396887f079c2fa8f6d1fa90f0e1fe80f8853f10fc7eb829f07851ad621a86b48f871d4c3e187928d3f10d410c85bf1efa3ebc34f81a0907310143f5481980ba1a6a34cc0df006915b620281e712aa15b434c90988df3009437c459589421652301c3fd1031150e2a186028d5f080435787bc8c0722046db43cb831a0aa44074181831a203a09bc233004e) (q (ReplayFast.packedGroup 6 0x1521c5cd591abe0dee2dd8375886a0c2a1b5c783094a128c774413f8c663b02057caeb1dcd01fe07c801501ca078c3f9820d00760bf4030807f06d600840038083027e046c08b8519015e0e941d183cd0ba90dae2148c6480ff03e400a80e503c600ec17e84e300e2114c7628ecd0b7618d403f870a8637063413b4015802a087e226803a8313225c7394015802a087c18d834d019e06221a6c0cf18490c6e10f801500e20c6a19ac4bb0542230218dcc69031a3b5473985c31ab218d42f88ee8843f035c1df80150636087c06b83210762225c2e186db01a20e2a190c0d118410c6e00a803b01f2087c44d85c301ae03446aa8c21031a17b42c584d31ac602847e7888f10d635741068d5f07fa14ba09fc0610a3e04fc08c401581f200ec00a813086171ccc7d78f7f092e0e62184c0cf1ce50bee31a8ee88553114c76342a788a63552015c5190055087e038821e853f087c149cd790497033c76a421f81a2035c6ab41a18b1e055e80d85d88267021c2a140f984d6150a060cc850b62320a051c011090d00ee125803b00e209ac3468157014604cc43040a3807609ac2a180c102ae028c01d807104d6150c06b80cf01f218dc75380670fe6039440f820d03c610a464840f99af210dc328838f01f2083410f87f31d46133475085b51f760f0c1e540f9886e0aa40bb89d10ed21d8c0968fa91f86351c03382fd01ca04740f184ff07da0ff442380f91849055e051803b02ae068403880d7019e35e42e183331b05068603880d70526068406788071b150a4e06b81a1019e18dc6ba41a1819e35e42e1832082af00ec135854302ae03060d080c082af028c01d826b0a86035c0ab8637019e362a0abc2a902ae0a4c3f980e50c6a08340f181770ec63f0c0678b351b110a4e1e98c57031a1a946a3415785520a4c03387f301ca08340f181770ec63f0c40f8c7d0c6a06340ab8f2e8527033c6a140a38146092e01d86f50343035c01d40a3814601c401d8861007609ac3468133007609ac2a180cf01ae016c6b6869b184a062631a86370ea221fc6c540a38076028c42e40c184f614340cb40a3807609ac2a1824b04f61fcc07288fb03c6035c06780a3108e0a4421b81a0814708343ac875f1efe1ca47b58293086e10a40b981770c3e207405180a503120a9c1d5855701810a4e6c286f91ad90a461bd8c2484f7035c0e0424b80e2218401d4133886e04cc2e1821704f63df20d0c5031b0900ee01d807104d6150c0d08ceb0a1a33ac0c785990ae23f0c125815a849b1b343c683fd0c1a0a4a0d0c49b007609ac2a1824d1dc6143477181a11ce509460688d60849b126c01d826b0a86029c0d0850d112d06862e18332814f03446ad40899e7603446bd403b84d6150c24d803b0112019c3f980e5041a078c05381a119da16d439b876102ba092e31a86088343078c21b863703423b942148c690b6a140c7dd83c31d6d068640685b50e0210a426e8ec1103e31ca053c7f3041a029c7728ec70b6a2c34634837500361e5c75b40a781ca1fcc106880d0b6a078c0f286350e6e3f3c0538761031a0f4c413815c814f03446a985b50929022601d849b04d60224053868d086e092c7728e73042e0682125c24b0b6a137420c86371cf9092e73b824b0b861372044c03b09360224053ccd519da028431b8cf2811300ec135854301123b1c7728e731122079c25c87731f86211c63440898076126c13585430112029c44b889103ce02843b98fc3108e12e431b8c72814f39dc053824b8c6e3bea053c5c3042e12e405340898c6e0222120c59119d1068644881e70ae61dd43538641080e1ca418d80a482db079476340a781422c34636409f849617e2044cecb1cde0284768403b893601c41358543007602241c7809f19d2062c739806705fa1fcc072819f041a08dc05383a90c6a05b441f86370341062e21b8621042e170c14887750f96062a04fc637071e027c03382fd0fe603940cf820d046e078c05383a90c6a05b441f81a119e633c426187470852338c1ec8c128343188421b86bf06d604b43e5811d09fe1aac47283ec813f027c67985990c6a1b6c39983a91ed6094204fc4370c6a0dac3ba87cb013e085c2e1818b839e180c1f7409f886e0e3c73e8e7b0a4a130c3df83e9201239b412883d9099a314c1068812811301c41358543093600ec310808919d2339431a87df0c6e33c414f8ce3094200942f6818b00ae146436785dd07fa151c475859900ce0c2a044c26b0a86126c01d8089034223ec73940898c6e09ac2a1849b0076188404f806705fa1fcc072819f046e029c0f287df079a0f3c02b85190d9e046c04485dc82db11fc232851f0ad2093204fc26b0a86126c01d862102da225c10b82fb0c0e027c12042fb88560c2412082fb069a0cd40f1864100b61ea219ac6210bbe1ab433743098c4214ac29786a911f906862e18621161e06840f1842b0bbe1aa441f41a18b862c3c30186e6807700ec67781a119ca18dc6748cef0b760cd467941a18b7618d467887370ec2068466a80e503c6416465041a18f0e12e4609403b8612139c31b8ee702da00ec2748e731dd616ec0d044e980ce0bf43f987c101c900ee2dd84ff045a00ec77544e78c6e139c2e184e909ba3c02274c0d10b860cd46b144e789ce39e478080670c6a14942618eff20360fa43ed8ebd103e) (ReplayFast.packedGroup 6 0x1574291857f09a90d0627f83ee80ef41ec02cc13900b22154242831d00ee0c041a080dc84af0ec422188d8807f04e400b825707ba03f401f847509a9011600b82b70ab214142138183008a1f6409c8246884f0adc282804504ad03ce25d80f2884721b41bb43c9804603ce15b80f30a090e9e35d86ef08560ff41424141803a04e40a088c0873b0ec419542678762099a1c1d07b06d301a425a807b07ed08b67bd87cd04590cc615b88c0865b1a142d6432790de20aa18dc4f90c390c5e033881e858f0b1c3de40318f4a00c2174c41d0f1d0b3620a84f108f2149c2bf85810bae213a163c41d0a12080419685e2855301947c742678946221210cc8690b1d064642583f6824f004402d8423024d04d62e484d3056e1f9208bc2330bf61a2413382cd0d66076a086c85502720e9c08b40978f220c9a023c0d7005500ce0cc83bb148e0ba4019859f062e04341b4402b826a006e015801b019e309400382c7063500ae10c802b008e025c247802702a6000c2434097808e025c46980a30431052601c86370c6a109a04bc48f012e086402383c907c6064417084bb0ac605242338fd7070619b433f8635019e362c6c683311b0d045e2918541022d08661548007073a3d442df8218873b0aa40038497110d0b1e2df8d8c8433006c10c82768553123c023802701bf0aec4414047891e00ac1ce802b1106011c163402b826a00ac06f84e30b86033c18d8d3681bf00ac71783e3000e1cec00d831b18ad00ae441802b004e0aea015c88303820aa406f802700360b1c06782970afa17b46c581010fb2184c2f6805b0b863de42c7872b1ef61f342fe83fd0116361c1168ca70272162c07584bb099e0a8445181690cda36343e8802b089d08b6116843d043a1eb430242a9838206fc1a582c681bf138c0e081970332170c0678d670ae2189416c83bb0e423f0c7cb8403055100d601a80df09c1138e00d834c899b1b3c2f141d985e207620dfc0cf1b09011e01380cf008e1e5c6c24047819e019c0df820d108223ec6c38d8d087a0cf402344c78ca632421cec0cf0e22329a148c0cf05210136026839c897303446b244a581a234d224ec0d11af9006e00d81311105125e2df8495819e3632247c0cf1a6d120e06b8da684d7006c13581310a8511966bf85b91b01114e020822f06f911362e185b51d41111e2dd85b51ded10fe2df85bb1eb5102e2dd85b51ea50c9e30983270bc5101e64285b9190d0fbe7be8faf041a1b8a1f6c12902350fa60f3825887cb395c2dd8e6886530ca43b540d981b239642dc8e5a87c3026c428883e87a7170c2e08ee0879b170c1b243cb819a1fd21e1c6eb1af90eae06987f4874b38ec14dc0cf1a690936013824d05350d961b287350b7a3d220fac107053611440fa43a381a638ea1cdc447079a0b821c5c0cf1b010de60f58313041a10ac19e4371843a141a1b5c7130ca90d962e0873485bb060c19d86c305b90936263824d06c90d862df8d92866b170c2dd85bf1d610ca62dd85bf1c510c962da85bf1df90bee1b086e884570104115849c85df10f46af414b851e052a16fc5bf1aa10b662b88f971f76196c1bb42ad841a0cf2154c4e10d3215ea153c5c31ced06be21581ae84e7170c2df8e7e849b15e423340db85be036c052421f86e20daa10cc15504e507be20a832883db0a3c1bc40cb8906032a0e9c5790d45024e000809283a313cc0f7400782aa001a0d7c5c103a506562db81d082930524000848f07c905261e482ad106d03662df85bb1cd502fe28880bd85d623c205bc21d035d014e21e87f08077170c2b64015832a0eec5178053017e1fda003c03b000e02dc00a8196807702dc03880bd007635e2064c0c901b902f601d8007016e02f46a380070a1a220a05ec18f0b8609da01dc0cf000f001c05b801500763b8c0c7844d1d6e0ebc05e849118d23564192840b08561d8c2e6877c817b02dc041c87b0a85010e37e868e800f001c0a480b7002a00ec7718ec71dce063c384839b1dd60ea40218e730b86086c17d4043817a00440214007816e005401d800704323b8c1548c69089a3adc6ac87e901b21e02003c03b03da150c03080b71d8e00840038e7305fa039409c8083022d07b605b887a829302dc0388ed4816f035c05b40e3850e128c0a540b783da00ec22683bf01c6052405b803b01aa150c44b85c30e663dfc7b5897b066a20820a4c0b7002a00ec0388ed71d6a063c1d7821f0922319c83d82d90292128c3d585f2843f01c442240b7816e07b6071850d1029010e01080630472257c230839b099202d402183e0816f087c05b40e3802a029a05bc0d11aa60b6400a803b03da356c6aa8d3f01c61c242158d5f054e086405b843f18421e040f18d5d049a0daa0f6c2d905de00546ad8d3f15ba2b646b185c3014215c40f687fc85df00ec1538c2085b301c46ab422585b215ba03fc5bb0b6a325200ac07f01f2005407281e300760bf427180710c6a218406b80cf1b0e1d4437e815c80ff03e400a803b00e201fc130806107221fcc10682fd09c6089477382ef18d1089603083910fe6083417e84e301a2357c1778c2080ff03e400a80e503c61fcc106807f085220ba03fc07f01f2005407281e300760bf4271807104c218d41128d531d7e3af437e9058844b138c1b5838b044a10d40688ee6844b1cf41d482250376))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0a041198b6e3d4a071c635043d03760f480d50c8e25e403d801b01ae038c23586f701b9038e071801a821b1bdc40a40e3803e002407f8c2d1b62099c68b40dd913236b2064cebd0b7a39b205fc41f1a9216f46c840bd84fa01e2059cc5b0b62317204fc1e70d7a1862043ce7300563a6203bc07b12f101262068e00808b09cc1e98e70807f16e42de8e7e806f0cd41b2401b838600dc0268045003620c41f5801b006e03c400d8037008a01d42a1829300563bb405f8eea803700dc02280491a52356400d803f1af10126022830900920f8c01b8045009a018439f801f0272043403b82db068101260228049049501f677283811dc5011640a8037009a01847d0804501a200dc03e8061009a035c6af8d631aae35942858805021901f640a8049806e00fe22a82e10f32007c2294037807e0a8c40a803700fa00fc151803f113a00fc0998087006e012404f4087806e00fc3c2808701a235c46ba8d551ad61b7417384ea810f038c01fc087007e023e43e8542810f205401fc037007e01f626d8086807f00fc03e80370092091404787ba809308fc1298048811f03446a58d510d6a353a03ec07d006e021c04f403f807e136c01f808f047e094c01b8048811f00fc03ec4db013d01667ad8f21192610d42ec403f80fa00dc1e68061003e04e4043809f07220a4c02c803f09fe0b8c1f7831b05ce023a01fc13900c2007c42a8119063a0c0419f803e80b301841498139017a15f402c8645041a01bc27f808f0a0e0b8c773408f85c63d6a03ec03700fa021e11e8061003e04e423a82b70a0a01141f881ab0f361344059846308fa023a03ec08700c200dc04f839101a2035c18d807d1ac500fe01f905a817b08a4064409f827200dc00f826f073e01da043c0870e6211d2043c03701a2035c6b18d5f00fb359435a8d5680b306b400f81850d26094c030813904de0e7c0374049803e08fc3498393058a016414a8061027201bc06e83dd0092187202cc393047e018400f868904da229a01bc059006e0cbc1964037865e091402c8327065e01f401b808712f201ec39f8633110611e2043c06512f201ec39f82cd056501f6197824500b200dc4bc807b065e1cfc04f8327047a06b400f807d0082021c08e409f92f201ec193801f00ca20c4159863309e2105409081ef04d20e14215860d0b46269c04f40878a1212f4309874b08b21b54293403780b225e403d80370ef60c9c0438f331d2237347988f2d0dba0bac32a870f0e2613fc12c81e70a123caa043c97900f6227c44e80bd010e375205ec0e3017a064a071c0d11aed00de02c897900f60cbc418832f00b200dc4448de0806f0cbc07180650c8e00dc74f8e831d520ebc20840378c8e25e403d80e3065e1cfc193805906aa1ccc2c78f7f0706124428484bd09fe10ac47882eb006e37121c1c0651e420f6c7a843558ae23f0c2488355019a19dc6ec432f80b22052196c0871b99038e02c823b0afa0c9c40a897900f61cfc071824505673de47bd81411b6e3bb41f48ee48283033c0698d1c81c710741ef405992f201ec071814101c6016432382b306373b9c7818d5f1cf23af477884a3085d0ace071817981ae033c6c34045808a11d202cc059092211d203dc06508b608fc03d83868283227c796405980b212f420e84590afa050415983de80b3191c24880e307060c9c1fa8979003e04e402c826f0a3a0cbc02b831b065a035c6af8ef71d7a05e477f43f59b0e3b9c7518f530d2e3d6a1c1c45b13e9038e248847501c50e0625f8c6886ab18ac6c287e71a8d047608e83551dca35640bc86331dd10d560678d851b1a351c27286330ea1047678c8d671e423a0c34b8eb681c7191c248832712f2007c09c805904de14740a0811d06aa12f421580e303d20a8a071c3270702179c39f85b90b7a318473f8d511d1a038c755438187ea122c771838118d10d562488647070610ac243877f0e661dbc4018f7f07ea122c7718eb71dca31a477583af06aa2bba245c0cf059e359a1fac7331efe035c1b4c19b18e61764760411d85660abc02c851d09fe0c9c00f832f00ae0da421583f506360f7c08e848687bf184c2f185e10c521e4431c411d864e179c3bf87331efe0cb408e88490b9e176441384c6823b202c3ee811d0986035c2aa431b87be0c6a243c1e91d8e3ccc7488d6d0d2e3caa242c21f0e7911e67718eb7043e164a08ec49901a21e7205ac9410e662204644407b803e01ec05a406f823a01bc08c40378b5e176401b8c32873f0f7429185790b150b3e4a08d8301ae356a137c5770afe135416740bd8a1e02f20afc019001105260af8148849f009c127826f073d113e37b839b0a6a074c1e785ac83eb1aec377845103e9108631b8635004204e413e85ed0ba21a2c2c582b30fa2133c309844f0842133223ac01f02720adc1f8827d099510360158e1a878f0f1c264810683eb07d4264840c823f0044084811f08d1114e030813900ee123428b85d4882321a449e432f88220cba036c01100d90ce619c8424855b067c1464143855a050a10cc3b1043110e6106814285ab008c1f880ef05aa10e2146c28d085902b62848201083a22f4056809086fb130c29d41438afa01ac1be8143055510b62be8452884b18d4255436f802210944fc8201117a0dbc216446790ce220a213c12108f207bc245846887bb) (ReplayFast.packedGroup 6 0x6c43d783a081d309ec074804301ee035c014829081ef035c07b80ff02fa06fa07fc7a70b8a19cc07f8f1b01ea3d3207fc027062610ac0f5820d01fe065c03fc3bb033201fa07fc4df1e2d03de3d38027192632341bc8047192103d60cc83bb0b1e1cdc2b8908d0ec21fe433440e981d200aa065c5b90b76321a050c1eb0d6e0c4a021c043064d01e68468194808701e4021816c812b008c83240438c6a02541f180430b86009c03c80cb1dd2028405e834b1dca03d477186370bda15f434587d101ee0ea410f888481eb009c1f180bd04d631a42e181990776086c0238eea8143009c05080a31dc502861358c69033218dc77485c31dd6028410d8ee5075227e2065c637012a01e402180cb01ea03446b180d107c6170c01380a11aba354c3c185ed0afa1a2c3e8874f01ef041c44682e081eb03446b180f51aa6087c6ad837f1ac103d61358c208197009c052c0d50576150a04ac0790086029476a8ce90f4e3b9c10e85bd0caa3de438988f30c9a185477281e30a6a12f420e86f7085612c430685e507a2032c0958094814b01e405287a707ad029603c8043014a339c0868ced19de009c25986551f86117a052c079014a04341eb40a5808601e40528edb1db208741b5864c814b01e402180f5014a205207ac1c908d6009c7bc87370ae23dec3b080e901e21c1c77c8eef03da3572078cebd1d76079c30a40e9804e104a062c1b3057e191203cc0790e05030620a86ee80f301e403dc0d70de901e6021807900560c9c06b875d0e1a01ea052c6bb0f4e113a03dc6350f4e01ec78d8c8d1e9a2194438886d110501ee2de807b0512033c31583b280f708747a78c8f09da3d5406986f71bbd01e601581f5110501d601382dd0645012675d8ebd09be3ae2021c07502da01d4021818900f60124671863519e2339c67480d50b2a150c47d8cec809301ec0248ed500f23b9c02e815280f33adc21e85bb0d8e3b947dd83fd0d5d01261358027008e012431a802701aa150c03387f3045e088c2be85ed085a0bb43458079027a1f4402b404980f609ac0528eb700923b8c6348d590c6a038c0a58ee8814b01ec13580d50a861fcc0728841041a078c12680c1055e09f419d812d030e02940ac8326814b1d6439480d1014a0bbc6ab40c18fe6088c11782ed038e03a419d407f8cbe041423b407b90ce146c0f582a503d6088c117827d04160102021c07503120c9c0a4802700f609ac03f8ed5022e18d477481491dce3b8c63481990086356203fc07f1082205203fc07b04d6052431a80d50a8603940f180f71f8615c41eb85bb15d501ee1e3829880eb09ec23387030057033c06b802b1af101360118587046610b43444047852e04d200fc2bd0729006e30685aa8013006c0048075008e0124388808700f618d4026801f052600ac3a48ee70e6e202c11a87611022191c05e85fd07fa3ba410f8d59051e416435c864a808f002403f8009009a006c03d8635064e030406280470e221d54128826b01aa15c42a180d11ac6308421083b91ab5031603a826b0c6a035c76f8c671dba12841bf8ed708422112060c0c10012011c32383be8183002403a80d70c8e3ad205ecf1500563ada03dc00900f601fe07884d3066101ee004807500fe01ec79e80471dc901ee03f800900ea1c4403d808680ff02f4004807f008e203205ec0090c8e01fc0238711017a39b42fb8d3e817b0024193864700fe011c00d80a106963b0203fc00900ea127403d80090e2201d43dd407b864e007c426861880f3146403c83ec8013070c004406f88163cfc2d88f3c80cb01fc0604009801201bc03d80651d8e03147398ed50b8638041c98187047e007c77586471d6e02f477281251dd2163c39b87331f521d84401815903c61bfc1078ee2818b136c03d406580f6019400d40bd8b86079c07f84050f3e1312032c0d300ca150a058c1e3040608241588a0e811b027c6c2407b80de002403d8ec71daa3b9c21a85bb0c8e3adc2c7901b0bb21244634407b80de07cc037800900f63a8c74c85bb086a191c741858f2036176407a407b80de0c9c004801b011a1d2432381251106163c058807b017a03147ac8f4d0c4a124464640c58206163c80d8f790f9a1a3421a82e306c6176429683ff06e6111426b854d0a261fbc2488a9d153e1e8a03dc1ad019e361c03d82e281633c6c05882e3035a01ee27f807a817b42342c985f309223222058cf170866124463b408d80363cfc3238f15046a423431a8f41092232040a88d7880df002406b808d09b602c4762806f1cdd02c6092823f0c8e02c47368e7b1cfa09543e283af18a6094c73a40b1847e02f4037c8150b86007c11f869307260b140308139016202e4136842b127201ba05eceb51dbe3b7412a87c5075e319c1298ed6811b035c00d808d0eaa03140928ecf0c8e3acc250888501aa150c2488c65017a0af2062c0d7011a2bac3aa8374811b035c0048e711d8a3b6c2de81251dba163c84686471d6a128447585f307fa319c04680c481e71c8c7bf83b101e60e5a092c635003503fe0a38fa9058103762518d56818b0a5411d863e817b06b403081390afa08ec092407b827202f442a4065803e08fc34987ed0189002606e80ff1d8e39cc4bc807b1dce019400f82350c8e3adc449800918d103fe06e80fe81ef056407b815c823b161452340ff8036)) (q (ReplayFast.packedGroup 6 0xd601780f9004e041406b80cf006a35e406b80cf00d203d461285c101ae033c10c8d6680b308d41b8901b1e4201cc649403581ae033c01a84b71af100d606b80cf1b1a0b9c046402f819e035c6a380d7019e00bc07c802700ce00d4080810500a6035c06781070c6610dc2c787951f763ebc80d852d0a9a187c02c84d908e202142ec8f1b174e2eac78f8023067a04243c54085991a021463b410985020a0c11082130eed041e0088204820b18d4017410181f2019c2dd810100a610fa080c0f90fe608cc6c3403581f2019c06b80cf005e009c082810100a6019c06b8035020e18cc2c7901b02123cfc10c8f1a8213110c03983951e2a3c8478f83b5067a10e478b41079902323463b8c93088618cc05a8143192100d606b80cf071e00d46bc410580ce041402980d7019e05e42dc8d8c820b035c067810190ce35e207fc4c30336216c30b40f78762163c80d872501d30e5c25d83c8807f05ec0a8402f80f603e4013806d019e035c01f84370bde00bc2e18d6703423092017c289086e00bc042805b1b0e03a40ab875f02ba078c12d8d4681d3315c058c06700a502162dd858f203601cc612402f851210dc7418c7700ce008c0898f1b0b7615c439b858f1f861cb480d815b0c3e061c01787b9055500fe06b80cf007e35e2036c50101f100fe01f807a809b0e24074403f807e009c04285ef009a033c06b8d67184a095c6c386391b1a17040d3862500460adc5078d851b06078c058404d8bde021401f80f9004e033c06b8d671a8e30941d882c7009a19cc6c38625065601b2026c1fd009901b6034806d1eae0ab47a84085807e03e401385ef051203dc37b80cf01ae02146c240f781ee1bdc0748ea11d0e316c31b87c51d5903de2e2827b01d31bbc20d86bb0a42082c3f982fd08de1b6413f40858b6e0d9a01fc0f70392009c07c80dd00d20e3c06b80e9010a21e407f8625020200fc7a54101834e125207fc027071e03e403480f701ae03a40428f5d1eaa139434b875081ef009c1c780f900d203a404280d7037e009c07c80dd01d2035c2f780f710a6189401f8e9e81ef0e3c01a40e9882e1bba06ec0d7069902160428426817b3af40518eda816f17042db8efc8163107404540a59d7a3b9c4048f00814710dc1d889d281433b7476a87e31d6902662f0808b0c1d025e75d87e31df1024e1c780931012130c0cd86171d7610ac1d4871b0579024e76087e31e0901f603e85a4810f0ec43df87b303721762042c83d024207bc00086230c4217fc344408388223bd203ec88305fd01ce22185d880db224c49e4047912618ba013c327004e011c0b640538046044a023c0270e05010e119825b0cce17ec0de86a0807f004404284731fd20f54093904a806b017c20b8109095a104c01a82150126157c088811f04661a8201ac05f082e04242568413042a024c2af83c0805701ac41a40278056090401f802b004e010c01a8047014601240368ed51dda0d2c77282970bda15f477580531dce11b43f680970c7101b6015803f008e009c01a80a3009209ac03680d11aae142c1a582970bda15f46ae8d63020202dc3ec8d5f0c260262036c02b008612e2024c3bf1d6d011e01a802b008e356406685c71b6d011e01a85c7102900d601f802b004e010c07f85c100da09ac0248ee31daa31a40cc80731d6e0eec0238eeb04360b642c787370b36100c3928761006901ce01382bb01050126021802b007e03fc03685c100e601d40538199077603440248d5680eb09ac19040738056009c05283be80db17040e480270f4e104c127806d1dc63adc773821d02be0bec63483bb00fa107425e850908560cf477580b10c661622036c02708261e9c0e4806d0eba01d41508321014e170401380d11abe011c6b1859b092605a2036c413077d012628588850e663ef4316849f0e46200c1ff843b00e500fe015824100560624036803f01fe00ac01380491daa028c02e80bd02a63b9c21e82971dd61b1c19e85d31dc9012603680ff005601740a9804915d501fe0ac81e310ed01b601f80ff0056009c3d3806d1ce63b9c1bc82971dd501b601f802b112e193c01381eb062602ac07b8814807f03fc0158027008600fc135807f010e3b8c76a8c690b7e01740a9824f1dce10f403680bd077627341fe84051dca08042f0407f808600ac07f803f112e09ac015805d02a601fc57580a1014e16e438a80dd0b3501fe02e81530056010c074807f1d7903a6013871500da3ad2050c71518cd01fe135802715d6210409b82330cce17ec15a82710d11012638a83d6807f009c3d3803f1ce63b8c77381eb06260834215841302fa3adc772807f0b3a31a201fc15f004e104c3d380491cf239d4629803f1cda166c2518d3e8093009c20987a703d60c4c0be820d0856028402481051de203a477b4105804e1e9c209817d03d60834189842b009216e405383bb00fe22142518d5c81431e9c0138c5318da31ac0508c6e81ff010c015805789723bb2015c07b0056015c02180ff0f4e05e207fc37101eb035c24a40e98b6603d202bc02b00861e9c07480d701fe3a8c013831308a207ac111806b07361e9c06980571bb903fe0e08027092a0de4013831308a207ac111806b0736034c14b8de100af17b4216805702520bc428b811a81ef07ac111822f004e0c4c3d381fd0b1a01042bf83cf03a6) (ReplayFast.packedGroup 6 0x1cac116401b80fa009c00f803f0036012c06780d701a6150c0238d79086e006408f8d67010a06cc32282530c421d4c2b7834707520b44115807f0da617741fe89cd0c6a1cea042c0cf01ae35e46b38019023e360c1d789410e7a1cec2e1863a808f009c00f801b0096034c2a18861086e035c02380870e92250404281b30c8a094c1a3824704ca097c2d583a90e322732042ce9f010a3d32043c067033e0a3406b80cf1b0e16ec167408586e2021203fc1b30c8a0314331856e8097057c00f4047807e217200dc079007e007c013801b02be011c75b8ee50e023b52023c15f00b201fc0238ed9086e13744a08efb0e623bba023c01901a2011c1608fa9066e355a023ce71008e012c3988e7480ff01640468eb4803700fc03c801f0032009c0498eb71dca006c76a804b0c923b8c0438ee68037006403f8ee7088616c41958f7912820ea44798ee30366094c106801b0bf1024e01f8079004e007c00c838f02be03542a1811f006a075c049894104c20dd426e8f010e623bc2049ceb5016a3af2043c1b30bf5020e2268e990b6e3cf203fc06b022501e600f863d110500fe01f863d003d01ce6ab85bf1ac901b676e85bf1e0d016602c85b5054d01663768ed8809b1d9c08d4035888e00d2023c09f1ce100fe01f807c80873b942db8e72807f007c00c80de805f01a441e401f805e0904013801f086e010c07c802f007e011c41780b10341011e021803f004e007c21b802f01f2011c121843718d2314c2e1830a808701b40178048807f009c017806d003e010c01f804d0ece10dc0d0404d886e011e1d880e30e7900fe21b803f1d79010e637837b18d1007e00f806d004e00bc07c8043105e01340238261004e03e4017801f074e18cc0398069071e0864449881700f201643108263097a107422b80990fda184a03cc3b1033204742cf81e30c1a1d12039c1610461011e4178eb51d6e01a431a86331d863b0426180731cda17041c786db0b1e202c02382bc80e7096c0b081e305863ae2026c02701f200bc036801f008620bc02680731daa3b7405087c50f563b7c01180f280e7009c017801f076212f4215848480b33bd42e08e74809b171475a804d1d6e3afc2c787371016406c84687611086024c28281870d1e354a026c0690dee3b0c2e080531cd9011e80d884301fd010e00f806d005e03e40138043008e013407b858f203601ca026c047004e3adc75e84430b1e406c0118399033612ec76083f1056e156409d818305aa067c1234047804e011c1d8804d0c6a046c03488930c661d7c02c83fd06ee1eac7bf807380e6029202cc06907620e3c1fb83f90a3a11a423f84810bc2078c08e8159030e16ac0418ef0809b0ec4026811b00d2021c39380791dce3bfc02c87e30f563dfc0744079888616e439e88291e0d01667738eff0f8a3c02026c3b1071e04042ec87b51f2e108c0504047804e0e3c75a80bb0191010e07c802718ce31a40218c6f0886163c80d819b073231cc25d82b70ab20b540cf8356808731bc08b85bd0c6a0134629401f80da009c01780f9003e010c023807b086e16d40518eb709ba3b0402c8ec30a160fcc7d480230d820b04736405984860edc736404798c631b463484050b6a13743f58c730f923e5c7c38633094231c2021c447086e036c0218ef7016a3b92021c43707c6028c05e803f816a3ada00fc01f00da00bc01380f9007e319c75a8ed91daa0ec40218ee10b661b6c76f86c10221010e12180591ce100fe01f801f00da00bc01380f900d218d403c804300fe007c02380f8808731b433285711ef23f0c7bd802300861c1c62940799d76011c02c8e6c807f009c07c802f00da007c4178079012e3b7475a8ed91dc200fc6ab40978092011c034807f816e086203cc103004e1a34121807f1dba2e0c5c28ed9014201e4738407f804e1aec377842b07fa0a141218e6d00b23aea023c06900a5007e00f806d005e03e4013807f012e011c07884431dce3af41d8858f110a406c2fa40f1812e011c04b858f203617641cc8eb7098604fa04bc633020901fe31a801e806b3b642d88eda803f01b401780f9004e00d4092801f1d6e3b941ce8ee6803f049400f84431d7a3bfc77b8f03007e357a00fc125008e025c1c780f10b1e1cdc80d8761003e14142be818700fd011e1d68069008e16e42d98ef6808f3b0c77e80471e05025e04b858f20360da204bc10d03361ed47cb80970d3a16cc3e28f06824b318c6388c6d18ea18c46104035871e0404092803501e311ac2c78f7920363dec2ec80f11cd904966318c7118d2319c6368c6f09421bbc2d88660806b0724026803507623ad208fc067022502c6058827281b7036c63440a7814e3b8a08dcedb0b723b8208bcc750b7231ba088c3b71ce102de05b8e7f0b6639da086cf090b663bea084c67301a20b246af410598d231d4637837d18e5040621586bb06b9036e63780b58b760c2a04fce771cfa16d426e408d886e0c2a03dc80d1dc9016630c87e70e26061c097864c806b00d40268e77065639e201aced906563b6a017c07b004e00bc01a80d7086e0414067808d1b1a016417380cf0b86163c2839099013e406c10681e301b602d478d85d9191902d62e1858f1f521bfc05a8d6681b73c642ec8c8a811b009c01780350b86041a042c21d0b8610dc7dd873705c6218c396852d01b5))) (q (q (ReplayFast.packedGroup 6 0x5c07681b5002e014400d82fd003a31140698c2a80a3005c00d81a3020a0144076835080a3041400d8053002e069400d805100ca0c140fd82cb02c9041600d801700a2000c0028105034a20042fd8064820b006c00b81a9000a01440d180ed020a076c29c81f700ca053c02041058036068c11782330082058c03240ed85e60be200bc017024a03b404983a481db16ec04980ed1bd5005e092801680730844018835b05ad005e00d80fd002e00e402d863501fa09ac089811d020a38f208ec0fd04e9044e07e80c6820b03f407281e3074a0c9c06b8e631cba0a240ae87590ebe3dfc846831707ce392201cc01b01fa00e462240fd829a006201cc01b023a006427a4017803600e400b81250ffd03be62485bb189d005e01c8327000e0e9401c8017064e16ec076c007024d02a637083e4809f034c72040178072005c1938007005a001c1d2403980720062016c5b50a91005e31a826b0c6e0414016801701fa013c3e14017802e03b40778349057e06ec15c404f809e089200dc0a9003a006c00381130b861b12089c1130152007424d801a822702a400d81130b86001c00e80710ec9006e00d80e88267352c2dc8d50807f00fc43c401b8266035c00d41338b82363406785c11dd902ce2db85c11b2616dc2e0811a815302a4059813318ae16dc6454133816602a406b8c530b6e31b2059c1310166014400c40b3815204cc09880770166024c0058978816702cc2de85b7192902a60988093015204ca01ec03d192504ce09881330b8604d462985c30dad04ce0988133026b0144049413384923202098c275011904be0608e48825b04a4095c7cf1c5d04a62de8127932e3982092c007064d02fe05f8123800e043208ec2390fe6220a089c007003a15d2083c7b1061d03de364819d0115026e04d86f30a5502fe2df80f4815b034439f404b8e76034402540ab81ae3592048c45700d214741fd408d891e38f2006c00d0719021e06880f680eb397c2d98e6480b71454069848280ab034469e403b917a0ba420e8509097a14fc04880ad018602aa013ce610b62397a012c67b1a75005669d85b91a79004601380150f4e004408e80d1004a1e1c05740258eba308200ac11d0e6e1d840088007004e01d40c68787108e3f3c06881cb04c235940438d5e8023047401380111daa1e9c77387870eba31a2008c11d002215c43fc873720121d842c78fa9211a1c9400380271dda0e3c012803b031a1e1c4238ee51f9e3b9c0f18015041a1bfc771403d81a230a2008c049004e004441180f8804f00f401381e4807b3b1c013c107023a009c01e87331ed6163c392901b0c9e015407880d1013a328202acc69013a33a201ec49100aa03e2013c03d01f2016c130824106661064013808d014e02fc057403d81f200f40f1805501860ef41fe826102261b9a02ac055105d00f62b88fc31ef23dec4238159039e05bc01e882e823b0074415411b81a23d5a083c04902da047400e811b064e106408384b700f5041e00e8327023a0ccc003810704c210dc053818b015e1a7c1858eec820f00741938419020e3b6208ec24102370434024816d023603e4068812300aa308208dc0f902460154634410d803a0c9a082c621095e159426a4055831a1ccc0c08fcf1efe041201ec733101e3dfc7b5818702ee015410683a90079041615080b08203089c3e340e1859216cc6ca40b981ae3632010c02108c202e205fc18b1dc900760fc801c811f16d436f405f81f2010e03586ef0d76148417e87f30c021092012cec704d631a200ec0e9011e02a40478043003a009405f85b70f4e35ba012c00f01c20f14154802519490076047801d0086041402f85b710bd017e02f800f01a6038410c864f0201041600e8043011e04142db845d1ad1041600780d301c2117408d401d808635742db808f001e03841e2801d1941010e067800f00860412047c0e9053e04340078529011d0436007810c8237346483d8ca2815313cc05441199b5e16dc6ed411790e63632054c00f015207342a782071f4612243ab4113885612d2088c7f501aa0c4204bc0cf012d023e06780d7011d040660d907b181d023e080808e820b0384082410d8a52041608280d1102a41ec6504105811e41ec6744103882a0972080d07b194d010e068804281ff17042de8d9481ef350c3d38d4a819b03346e040f3869a31a2078c0d7064103ae03480ea8037034400d40eb87f614741f040e984f60622071c7f50b7e30e206fceed0b663b9206dc0670f4a027a064c06703ee1d6a062c3251db216cc770409f83c2027c0ee40a1814239ba054c0c5078a12f405481cc8107020c3d38078818b074425e81cd06da142205ec139003a03aa05dd0bd110502de06b806e816b035c74885b71e55026e04d85670a55017602e85ca8163083434840a581ae03546dd40a3913a3a42050ce710f4e39e204fc1f105ee010204bd02b078500b601680188127002400c40878a16170439b880b0c5a1c4c42b81ae80ff01fc042c4570c4215bc3a984f71076212c39c84c080ff1edc1f08561107d01f604d852b08ae0d0c37940798cea0464751404b85be3512023c5c10b6e03446c9403f81a235242d98d50803300641934027804e3de200cc01900f2090200fc01f19be1704689401f8b7a16e4670401b9aca170469f4019803e0064098801a804f) (ReplayFast.packedGroup 6 0xec006809300060ca406c87e9050e360201ac03d006200340498e6b006a02fc7a4403d806200340498003006a0ca406c87e9050e1cba01ac00d012600ec0024031801a024c002803b0099009e03381dd041a03940068093000a067c3d283270076000c06c804d0fd202fc1438464801b0034011803101cd005606880fe802702b4099400d8026007400a812b006200340098015006a009c00e85c10073015401240278f4e001400e8103004e00ae0158002806b004c00a801d0259006e00d8740802b001400e819f03f6036c0728015019e1db2006c013003a0014006819f03f6036c07280d88063019c03480e90b860a7a006c01d001900b671d85c31c55004e002801305a61002015c3a7018d009e5a1812e804b39942e08e2e803716f42e08e6a8027153c002400d801612942e187ce80171d347174005800a002c0358013001a024c01381a501f21fcc17e85210d761bbc2828338801b004c0068005001600ac00280250027003400280130016006c03a80d100f5006e00d80910071004e08480cf0025006e03582330c36012435083430605004e16480e11b21003600e800500e2003406f80cf022d003600e800500e2034406b8d650b663572005c00d001616dc2a4800b000a007403880b2801b003400585b7000a01dc00c80230062006c00990bd0149006e018802d0036002c2db80050006035c05283a71d7500c6006802d000a000c00d800b0b6e3b940188f19074e034c08c40319dca01dc0118019002602ea016c00b008e21e200dc00b003600b43c4401b800a002c2db87a71d9600143d380b4801b006c03c400b80160034338802d8106006e06b846a801b001400587a70145002e01f8003000a002c41283a70cd5002e00580230126001400990bd0cd5002e0028017025500160028059012e0016005801b00620014006802d074900c603780d7006900b6005801b005a00142da85bb016e3bda002c233000a012435981e0800b08cc0d1800503521a4c0a780ed008207dc0ed402d8b6a003472085b5001a1c1200dc00d012600b404983a5001b048c005c043019e0312001c0030016006c01885b3001a3d0c06880428063006c006800b0006010c0688f3c8037000c006800b008616fc00680030b6a046a006c003003616fc00680bf00ad00360068003003616fc005871701a2399200dc01b001a002c72a800d0016000c06887168037002c00e804f00a6006c01881df03c60784106832713720222018c03106be0d640278063003a016c2f38051064e00f402985c50016000c00d806d03ba08341358b851706339c7628ed706061dc43b4876320363f0c3fc8065031e0c541d7815901f6041c4bd84d70a62167c22084310faa20cc0a2406d8402006a032c3171d6900c6031805b00a6002c00d806d00ca00c417b853c80cb018c005801b033e14f2027c05b007a014c001801b00ca01b402781ff063e1b22027c7a5009d01b60ef81e103fe1e92032c0030016007402d803d03761d4c2b7868706be03dc0f183d90752018c1938eb500da355c14784a91059018e0058860809f018c0f0403d801600f42df8c8100160344027405380a616fc005801b00ce0442029c01b00ce150c00180d51115003600580030036024c029830503f6156c00682330cce047c29c83190801014e00d80930016000c1d682330a96014c03380e301a61992029c01b0006002c02983ac8093024c12d823303c207541a985828017006c00581f90125002e00580650c9e012203dcd390b6634f2032c01b022a00ec028807280bf033c69e4049800631342d98c50807301ac07e825b04661a840ea803906860d3c0bf86f28017017c2d9800b00f6035c067800b10e6017a005c0650036002c03f8049003601ac00e8327011e129c03f800300b6019403e80a6811f01fc02d87a702d901fe03f801b003a016c032800b0f4e0c9c03580d7019e35b42538d6680ff006c001805b00ca216403ec06b00fa112c04786a104f2018a03ec06b00fa023c0dd807e811f08dc035803103fe040408740738f4e05f425e841d0402115c04c406581e203ca01ec0030079017e02f800301a202aa02fc0030b9d0146049800300be014406c804d017e0e2c001804d019e1cba031c52b068a00c40dd856f0d06026a028c01b00c608e402f8065154a030c028406580ca033c03940819c8a16fc71d407380ca017c00180cd0b7e0f2a032c05f0126000c38b8073017e0eaa02fc01b0102016e02d8179015e016e00185b900ae000c2dc80f480a3000c00d80510b7e16d445e8c9680a3000c00d8c870b6622f4641404f80061c7a021c08f06c235f2006c0030196101c2df8c9a80070034049800d0036000c1728027834603b43f0400d800600340218025802e009c06880248087000c006805f003500e603583530c1500ae021805a802f0074038400d80360e24001400b801a00aa001c00300a2005c00e801b0072002c0db8801005a007471d801d053500e60288017003a1ffa001c051002e007400d80650152013c62485b5189a00e40fd85390006059c11387a5038a1b44364404f803a03bc06485a1020a013c00e83a2809f00742da804f0209032600e80c9020a0e8c2da804e820b36a42da87f481df002c00e82f500b502a600b801b00ca014400e80a901de07ec0b1800b02d618d414e40658036)) (q (ReplayFast.packedGroup 5 0x2440008187033206340048e310b82399a004c0050c421d4c2d4808509ee0642000c013002a0034049800b03c605643ac8f6b0012170400085eb0071000600581e3000600540ac87591ed61d7c00387a7002e01a40068093000a3414669889302ea33fc15080008013002c0f18003002a05643af800700261e9c00b8069001a024c00280191996336400488930542000466b4019801a024c00c8d2d01a2009200cc005000e005c009800b03c6005400482a1000205643d385e7104a1d647b587231efe000c04e80871d2100060348121082a13c401784490a2e0004204810b070a1f5c1454013802e0054001800d0126002c0f1801f0036063442387591ed605cc10b8012802f0054003800d0126002c0f180050066005c00d8009054202f4460801909de103c3bd40198006005400581e3108e1d647bf8009054202c421440099142000a003c015002e002400380210b2e018400c4021802e00240038003031a002c0f188470eb23dac0b98217009500660048003031a002c0f188470eb23dac0b9820d1efe19741508017000e00dc09c869100421e1200bc00b0402001200ac00d064d002600a800d01260024005800504021f4a00ac00d012638f4006809304e900260e4800d0012035c3a6400b801a009c00b80930032002c06b8014803300642e18017002a003401580070ec900ae0168019802a009c13d4017804e005c13d8014802f0054006800500321e9c049802d002e00ac06b812e805b00542e080f48033003400c8017012604a200cc015004e035c39f4015804e003400c802d006200d400a873e806b00340138019005a004c018c00d003200cc19387a70bce009c016806907c6001400180930062063401a80e90b8233d42f584b70ed2224c76140358142170476940338e3a0012018ce2b0b823912016c0050006005c06080931c6e38ac1d381290f4e38e200cc027001a002602280190062001c004802c806337b42e18dfe8033011400c8327000e00b2013c00d000a000c033819f012603940ee802700620c9c01a80330c4203dc04586870b4e0ff41d48633007a02043ed908d06ee00ea01ec00501160ff403380e50f4e03ac215803b00060ddc142908d0fb638e2019c1dd04720c9c2f3820d01260014001867d007601cc0e480050b8a000c04087e90fb605cc392908d0ec63f0c3fc8847061a00cc01e403b83ba08e40028003005200ec1b78ec30b7e3ad201ecef50b7e3b5a01dc03b03b900d603381dd01ca00c401a803b847201cc0024035801a00d42df8860806b0c9c049800300ce077410680e500be1fa414380b8806308340068093000a00c401e80350b76) (q (ReplayFast.packedGroup 3 0x340058008801f035c000400d82460022000c0090002000a004c13101260554002c327000a003c04a80f8800b0c9c0028009064d001600e808c8007000c074817101ba00140b880f0800b05c4634400381d2000c002400b82e211ec75480110a850016086800a8007000c7b580051f860174005c017026203e40338015001a21d40054017812604c200ac35f00460abc183400b8016027a009c553000100460698000801b0d44049400b80ce07dc0ec4009803a09d2003c18d000d00060008010800f000413b4005800215c2001c733000303e400380010dee0012000c00b000a080400a800700d2000c00680930026) (ReplayFast.packedGroup 1 0x5001200040038001001e0d340048003000200a4007800b002611ec06986568017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33033 : (runProg 6 (evenMask 217) (s33033,get4 s33033 0) p33033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h70 h74 h75 h89 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u6 := (R u70 Z247 70)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have good : Claims4 f s33033 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u70 Z1131 70),Z5781,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1927,Z6689,Z1927,Z1927⟩,⟨Z2833,(R (R Z7515 u89 89) u105 105),Z2833,Z2833⟩⟩,⟨⟨(R u70 Z289 70),Z5040,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1309,Z5922,Z1309,Z1309⟩,⟨(R u112 Z2064 112),(R Z6856 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3086,Z7643,Z3086,Z3086⟩⟩,⟨⟨(R Z617 u74 74),Z5415,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1514 u89 89),Z6312,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2300,(R Z7138 u105 105),Z2300,Z2300⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7728 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5635,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1753,(R Z6500 u89 89),Z1753,Z1753⟩,⟨(R u112 Z2478 112),(R Z7271 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z5809,Z1168,Z1168⟩,⟨(R u70 Z1966 70),(R (R Z6753 u74 74) u89 89),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2867,(R Z7546 u105 105),Z2867,Z2867⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5283,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1360,(R Z6004 u105 105),Z1360,Z1360⟩,⟨Z2144,(R (R Z7042 u74 74) u89 89),Z2144,Z2144⟩,⟨Z3125,(R Z7668 u105 105),Z3125,Z3125⟩⟩,⟨⟨(R Z695 u6 6),Z5480,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1556 96),Z6363,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,(R Z7198 u74 74),Z2341,Z2341⟩,⟨Z3351,(R Z7753 u105 105),Z3351,Z3351⟩⟩,⟨⟨Z1015,Z5684,Z1015,Z1015⟩,⟨(R (R Z1812 u97 97) u115 115),Z6535,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7405,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3617⟩⟩,⟨⟨⟨Z179,Z3854,Z179,Z179⟩,⟨Z1195,Z5831,Z1195,Z1195⟩,⟨Z1995,Z6797,Z1995,Z1995⟩,⟨Z2962,(R Z7583 u89 89),Z2962,Z2962⟩⟩,⟨⟨(R Z379 u6 6),Z5353,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1424 32),(R Z6141 u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2201,(R Z7084 u89 89),Z2201,Z2201⟩,⟨Z3175,(R Z7695 u89 89),Z3175,Z3175⟩⟩,⟨⟨(R u75 Z767 75),Z5538,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1600 96),Z6402,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R Z7228 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3437,(R Z7800 u105 105),Z3437,Z3437⟩⟩,⟨⟨Z1038,Z5724,Z1038,Z1038⟩,⟨Z1843,(R Z6576 u105 105),Z1843,Z1843⟩,⟨(R u49 Z2699 49),(R Z7443 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3877,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1232 96),Z5858,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,Z6828,Z2022,Z2022⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7614 u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z545 75),Z5386,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1478,(R Z6196 u74 74),Z1478,Z1478⟩,⟨(R u48 Z2255 48),Z7117,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3224,(R Z7711 u89 89),Z3224,Z3224⟩⟩,⟨⟨Z921,Z5574,Z921,Z921⟩,⟨(R u96 Z1649 96),Z6448,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),(R (R Z7245 u74 74) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3496⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5750,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1870,(R Z6637 u105 105),Z1870,Z1870⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7472 u105 105),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3769,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1141 70),Z5785,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1946 u6 6),Z6704,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R Z2838 u115 115),(R Z7519 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u70 Z293 70),Z5147,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1316,Z5938,Z1316,Z1316⟩,⟨(R u112 Z2071 112),(R Z6863 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3099,Z7648,Z3099,Z3099⟩⟩,⟨⟨(R u9 Z637 9),Z5427,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1521 32),Z6328,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2310,(R Z7152 u105 105),Z2310,Z2310⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7732 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z990,Z5645,Z990,Z990⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6505 u89 89) u105 105),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2483 112),(R (R Z7275 u74 74) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨Z1180,Z5813,Z1180,Z1180⟩,⟨Z1971,(R Z6763 u74 74),Z1971,Z1971⟩,⟨Z2879,Z7563,Z2879,Z2879⟩⟩,⟨⟨Z333,Z5303,Z333,Z333⟩,⟨Z1375,Z6020,Z1375,Z1375⟩,⟨Z2156,(R Z7047 u74 74),Z2156,Z2156⟩,⟨(R u121 Z3132 121),(R Z7672 u105 105),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z707,Z5487,Z707,Z707⟩,⟨(R u96 Z1560 96),Z6368,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,(R (R Z7208 u74 74) u105 105),Z2345,Z2345⟩,⟨Z3384,(R Z7776 u105 105),Z3384,Z3384⟩⟩,⟨⟨Z1019,Z5695,Z1019,Z1019⟩,⟨Z1818,(R Z6542 u105 105),Z1818,Z1818⟩,⟨(R (R Z2676 u114 114) u115 115),Z7418,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3632⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,⟨Z1199,Z5836,Z1199,Z1199⟩,⟨Z2006,Z6810,Z2006,Z2006⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7590 u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z385,Z5363,Z385,Z385⟩,⟨(R u32 Z1432 32),Z6152,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2224 75),Z7089,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3182,(R Z7699 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5547,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),Z6409,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R Z7233 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3454,Z7814,Z3454,Z3454⟩⟩,⟨⟨Z1042,Z5731,Z1042,Z1042⟩,⟨Z1847,Z6592,Z1847,Z1847⟩,⟨Z2743,Z7449,Z2743,Z2743⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3885,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1241 96),Z5863,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2028,(R (R Z6832 u89 89) u105 105),Z2028,Z2028⟩,⟨Z3044,Z7623,Z3044,Z3044⟩⟩,⟨⟨(R u75 Z557 75),Z5393,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1485,(R (R Z6208 u74 74) u105 105),Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R (R Z7121 u89 89) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3229,(R (R Z7715 u89 89) u105 105),Z3229,Z3229⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5582,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z6460,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),(R Z7252 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3505⟩,⟨⟨Z1104,Z5757,Z1104,Z1104⟩,⟨Z1879,(R Z6644 u105 105),Z1879,Z1879⟩,⟨Z2789,(R Z7494 u105 105),Z2789,Z2789⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3793,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1152,Z5792,Z1152,Z1152⟩,⟨(R u70 Z1954 70),Z6734,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2843,Z7526,Z2843,Z2843⟩⟩,⟨⟨(R u70 Z297 70),Z5187,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨Z1328,Z5969,Z1328,Z1328⟩,⟨Z2084,(R Z6867 u105 105),Z2084,Z2084⟩,⟨Z3108,(R Z7653 u105 105),Z3108,Z3108⟩⟩,⟨⟨Z654,Z5440,Z654,Z654⟩,⟨(R u32 Z1532 32),Z6344,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,Z7159,Z2315,Z2315⟩,⟨Z3326,Z7737,Z3326,Z3326⟩⟩,⟨⟨Z995,Z5658,Z995,Z995⟩,⟨Z1770,(R Z6511 u89 89),Z1770,Z1770⟩,⟨Z2628,(R Z7283 u74 74),Z2628,Z2628⟩,Z3591⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,⟨Z1186,Z5823,Z1186,Z1186⟩,⟨Z1984,Z6784,Z1984,Z1984⟩,⟨Z2892,Z7572,Z2892,Z2892⟩⟩,⟨⟨Z347,Z5312,Z347,Z347⟩,⟨Z1395,Z6114,Z1395,Z1395⟩,⟨Z2179,Z7072,Z2179,Z2179⟩,⟨Z3141,Z7684,Z3141,Z3141⟩⟩,⟨⟨(R Z746 u11 11),Z5503,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1576 32),Z6377,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),(R Z7217 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3393,(R Z7780 u105 105),Z3393,Z3393⟩⟩,⟨⟨Z1024,Z5704,Z1024,Z1024⟩,⟨Z1822,Z6552,Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z7434 u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3639⟩⟩,⟨⟨⟨Z188,Z3866,Z188,Z188⟩,⟨(R u32 Z1209 32),Z5848,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z6817,Z2014,Z2014⟩,⟨Z2999,Z7601,Z2999,Z2999⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5371,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1446 96),Z6168,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2234 75),(R Z7100 u105 105),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3193,(R Z7703 u89 89),Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5557,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1627 32),(R Z6424 u105 105),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),(R Z7237 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3464,(R Z7822 u105 105),Z3464,Z3464⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5742,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1853,Z6608,Z1853,Z1853⟩,⟨Z2750,Z7457,Z2750,Z2750⟩,Z3670⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4858,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u96 Z1247 96),Z5868,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R Z6836 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3060,(R Z7635 u89 89),Z3060,Z3060⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5405,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨Z1500,(R Z6224 u74 74),Z1500,Z1500⟩,⟨(R u112 Z2279 112),(R Z7125 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3251,(R Z7719 u89 89),Z3251,Z3251⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5586,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1712,Z6476,Z1712,Z1712⟩,⟨(R u48 Z2465 48),(R Z7261 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3515⟩,⟨⟨Z1122,Z5764,Z1122,Z1122⟩,⟨(R (R Z1896 u5 5) u33 33),Z6660,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2797,Z7503,Z2797,Z2797⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,Z5800,Z1161,Z1161⟩,⟨Z1958,Z6745,Z1958,Z1958⟩,⟨Z2862,Z7536,Z2862,Z2862⟩⟩,⟨⟨Z308,Z5227,Z308,Z308⟩,⟨(R (R Z1354 u74 74) u89 89),Z5996,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6878,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3115,(R Z7660 u105 105),Z3115,Z3115⟩⟩,⟨⟨(R Z666 u73 73),Z5464,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1546 96),(R Z6357 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2331,(R Z7192 u74 74),Z2331,Z2331⟩,⟨Z3335,(R Z7749 u105 105),Z3335,Z3335⟩⟩,⟨⟨Z1005,Z5671,Z1005,Z1005⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6524 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R Z7400 u89 89),Z2648,Z2648⟩,Z3613⟩⟩,⟨⟨⟨Z174,Z3847,Z174,Z174⟩,⟨Z1190,Z5827,Z1190,Z1190⟩,⟨Z1991,Z6792,Z1991,Z1991⟩,⟨(R u121 (R (R Z2942 u89 89) u105 105) 121),(R Z7579 u89 89),(R u121 (R (R Z2942 u89 89) u105 105) 121),(R u121 (R (R Z2942 u89 89) u105 105) 121)⟩⟩,⟨⟨Z352,Z5334,Z352,Z352⟩,⟨(R Z1408 u89 89),Z6130,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2188 u74 74),Z7078,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3158,(R Z7691 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u75 Z761 75),Z5526,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1580 32),Z6392,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R Z7222 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,Z7793,Z3399,Z3399⟩⟩,⟨⟨Z1031,Z5715,Z1031,Z1031⟩,⟨Z1833,Z6568,Z1833,Z1833⟩,⟨(R u49 Z2692 49),(R Z7438 u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3873,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1218 32),Z5853,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z6823,Z2018,Z2018⟩,⟨Z3018,Z7608,Z3018,Z3018⟩⟩,⟨⟨(R u9 Z469 9),Z5376,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1458 96),(R (R Z6189 u74 74) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z7109,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3210,(R Z7707 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5562,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z6435,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7241 u74 74) u89 89) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3489,(R Z7827 u105 105),Z3489,Z3489⟩⟩,⟨⟨(R Z1089 u81 81),Z5746,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1860,Z6624,Z1860,Z1860⟩,⟨(R Z2757 u50 50),(R Z7468 u105 105),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3684⟩⟩,⟨⟨⟨(R u70 Z285 70),Z4900,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u9 Z1260 9),Z5872,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2048 48),Z6842,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3075,(R Z7639 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R Z590 u11 11),Z5410,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1507,Z6304,Z1507,Z1507⟩,⟨(R u112 Z2286 112),(R Z7130 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3264,(R Z7724 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z967,Z5624,Z967,Z967⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6492,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R (R Z7265 u74 74) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3524⟩,⟨⟨(R u70 Z1127 70),Z5776,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6676,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z2810 u51 51),Z7508,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u70 Z1137 70),Z5782,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1929,Z6692,Z1929,Z1929⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7516 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u70 Z290 70),Z5053,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1312,(R Z5926 u105 105),Z1312,Z1312⟩,⟨(R u112 Z2065 112),Z6858,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3087,(R Z7645 u105 105),Z3087,Z3087⟩⟩,⟨⟨Z618,Z5416,Z618,Z618⟩,⟨(R Z1515 u89 89),Z6320,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2303,Z7141,Z2303,Z2303⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7729 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5636,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1756,(R Z6501 u89 89),Z1756,Z1756⟩,⟨(R u112 Z2479 112),(R (R Z7272 u74 74) u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3823,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1175,Z5810,Z1175,Z1175⟩,⟨(R u70 Z1968 70),(R Z6756 u74 74),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2870,(R Z7547 u105 105),Z2870,Z2870⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5284,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1364,Z6008,Z1364,Z1364⟩,⟨Z2145,(R Z7043 u74 74),Z2145,Z2145⟩,⟨(R Z3127 u57 57),(R Z7669 u105 105),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z697 u6 6),Z5482,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1557 96),Z6364,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2342 u105 105),(R Z7203 u74 74),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3352,Z7763,Z3352,Z3352⟩⟩,⟨⟨Z1016,Z5686,Z1016,Z1016⟩,⟨(R (R Z1814 u97 97) u115 115),Z6536,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2673,(R Z7412 u89 89),Z2673,Z2673⟩,Z3618⟩⟩,⟨⟨⟨Z180,Z3855,Z180,Z180⟩,⟨Z1196,Z5832,Z1196,Z1196⟩,⟨Z1996,(R Z6799 u105 105),Z1996,Z1996⟩,⟨Z2965,(R Z7584 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u70 Z380 70),Z5359,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u32 Z1425 32),(R Z6143 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,Z7085,Z2203,Z2203⟩,⟨Z3176,(R Z7696 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z774,Z5540,Z774,Z774⟩,⟨(R u96 Z1601 96),Z6404,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R Z7229 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3439,(R Z7802 u105 105),Z3439,Z3439⟩⟩,⟨⟨Z1039,Z5727,Z1039,Z1039⟩,⟨Z1844,Z6580,Z1844,Z1844⟩,⟨(R u49 Z2700 49),Z7444,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1235 96),Z5860,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2024,(R Z6829 u89 89),Z2024,Z2024⟩,⟨(R u121 Z3029 121),(R Z7615 u105 105),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u75 Z546 75),Z5388,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1479,(R Z6200 u74 74),Z1479,Z1479⟩,⟨(R u48 Z2259 48),(R Z7118 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3225,(R (R Z7712 u89 89) u105 105),Z3225,Z3225⟩⟩,⟨⟨Z923,Z5576,Z923,Z923⟩,⟨(R u96 Z1650 96),(R Z6450 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R (R Z7246 u74 74) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3498⟩,⟨⟨Z1095,Z5751,Z1095,Z1095⟩,⟨Z1871,(R Z6638 u105 105),Z1871,Z1871⟩,⟨(R (R Z2785 u114 114) u117 117),Z7475,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,Z5786,Z1143,Z1143⟩,⟨(R Z1950 u6 6),Z6708,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7522,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u70 Z294 70),Z5154,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1317,Z5946,Z1317,Z1317⟩,⟨(R u112 Z2073 112),(R Z6864 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3101,Z7649,Z3101,Z3101⟩⟩,⟨⟨Z647,Z5429,Z647,Z647⟩,⟨(R u32 Z1523 32),Z6332,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,(R Z7153 u105 105),Z2312,Z2312⟩,⟨Z3318,(R Z7734 u105 105),Z3318,Z3318⟩⟩,⟨⟨Z991,Z5647,Z991,Z991⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z6506 u89 89) u105 105),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2484 112),(R (R Z7276 u74 74) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3568⟩⟩,⟨⟨⟨Z158,Z3827,Z158,Z158⟩,⟨Z1181,Z5814,Z1181,Z1181⟩,⟨Z1977,Z6780,Z1977,Z1977⟩,⟨Z2887,(R Z7567 u89 89),Z2887,Z2887⟩⟩,⟨⟨Z336,Z5307,Z336,Z336⟩,⟨Z1378,Z6024,Z1378,Z1378⟩,⟨Z2159,(R Z7049 u74 74),Z2159,Z2159⟩,⟨Z3134,Z7677,Z3134,Z3134⟩⟩,⟨⟨(R Z720 u74 74),Z5499,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1561 96),Z6372,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R Z7211 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,(R Z7777 u105 105),Z3385,Z3385⟩⟩,⟨⟨Z1021,Z5697,Z1021,Z1021⟩,⟨Z1819,(R Z6543 u105 105),Z1819,Z1819⟩,⟨(R (R Z2677 u114 114) u115 115),Z7419,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3633⟩⟩,⟨⟨⟨Z185,Z3862,Z185,Z185⟩,⟨Z1200,Z5837,Z1200,Z1200⟩,⟨Z2007,(R Z6811 u105 105),Z2007,Z2007⟩,⟨(R (R Z2971 u50 50) u57 57),Z7591,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z404,Z5368,Z404,Z404⟩,⟨(R u96 Z1440 96),Z6156,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2225 75),Z7095,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3184,(R Z7700 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5548,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),Z6412,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,(R Z7234 u74 74),Z2401,Z2401⟩,⟨Z3455,(R Z7818 u105 105),Z3455,Z3455⟩⟩,⟨⟨Z1044,Z5737,Z1044,Z1044⟩,⟨Z1848,Z6596,Z1848,Z1848⟩,⟨Z2744,Z7450,Z2744,Z2744⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1242 96),Z5864,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R Z6833 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3050 u115 115),Z7629,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5394,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1486,(R Z6212 u74 74),Z1486,Z1486⟩,⟨(R u112 Z2273 112),(R Z7122 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3232,(R (R Z7716 u89 89) u105 105),Z3232,Z3232⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5583,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z6464,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R Z7257 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3506⟩,⟨⟨(R Z1116 u6 6),Z5758,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R Z1892 u33 33),(R Z6648 u105 105),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2791,Z7497,Z2791,Z2791⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,Z5794,Z1158,Z1158⟩,⟨Z1955,(R Z6737 u89 89),Z1955,Z1955⟩,⟨Z2844,Z7529,Z2844,Z2844⟩⟩,⟨⟨(R u70 Z298 70),Z5188,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨Z1329,Z5984,Z1329,Z1329⟩,⟨(R u9 Z2087 9),(R Z6868 u105 105),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3109,Z7655,Z3109,Z3109⟩⟩,⟨⟨Z658,Z5453,Z658,Z658⟩,⟨(R u32 Z1533 32),Z6348,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2318,Z7169,Z2318,Z2318⟩,⟨Z3328,Z7738,Z3328,Z3328⟩⟩,⟨⟨Z997,Z5661,Z997,Z997⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6512 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2645,(R Z7286 u74 74),Z2645,Z2645⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3831,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1187,Z5824,Z1187,Z1187⟩,⟨Z1988,(R Z6786 u105 105),Z1988,Z1988⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7574,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨Z348,Z5323,Z348,Z348⟩,⟨(R u75 Z1403 75),Z6120,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2183 u105 105),Z7073,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨(R u121 Z3144 121),(R Z7688 u89 89),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z747 u11 11),Z5505,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1577 32),Z6380,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R Z7218 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3394,(R Z7781 u105 105),Z3394,Z3394⟩⟩,⟨⟨Z1025,Z5706,Z1025,Z1025⟩,⟨Z1824,Z6556,Z1824,Z1824⟩,⟨(R u49 Z2686 49),(R Z7435 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3641⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R u32 Z1210 32),Z5849,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2015,(R Z6818 u89 89),Z2015,Z2015⟩,⟨Z3005,Z7602,Z3005,Z3005⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5372,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1450 96),(R Z6177 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2235 75),Z7106,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3202,(R Z7704 u89 89),Z3202,Z3202⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5558,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1636 32),Z6428,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),(R (R Z7238 u74 74) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,(R Z7823 u105 105),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5743,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1854,Z6612,Z1854,Z1854⟩,⟨Z2754,Z7458,Z2754,Z2754⟩,Z3672⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4865,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1250,Z5869,Z1250,Z1250⟩,⟨(R u48 Z2044 48),(R Z6837 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3061,(R (R Z7636 u89 89) u105 105),Z3061,Z3061⟩⟩,⟨⟨Z565,Z5407,Z565,Z565⟩,⟨Z1501,(R Z6232 u74 74),Z1501,Z1501⟩,⟨(R u112 Z2280 112),(R Z7126 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3260,(R Z7720 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5597,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z6480,Z1723,Z1723⟩,⟨(R u48 Z2467 48),(R Z7262 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3517⟩,⟨⟨(R u70 Z1124 70),Z5765,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6664,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2807,(R Z7505 u105 105),Z2807,Z2807⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1163,Z5801,Z1163,Z1163⟩,⟨(R u70 Z1959 70),(R Z6749 u74 74),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2864,(R Z7539 u105 105),Z2864,Z2864⟩⟩,⟨⟨Z309,Z5257,Z309,Z309⟩,⟨(R Z1355 u89 89),Z6000,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2136,Z6880,Z2136,Z2136⟩,⟨Z3119,Z7663,Z3119,Z3119⟩⟩,⟨⟨(R Z669 u73 73),Z5470,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1547 96),(R Z6359 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R Z7194 u74 74),Z2335,Z2335⟩,⟨Z3337,(R Z7750 u105 105),Z3337,Z3337⟩⟩,⟨⟨Z1009,Z5678,Z1009,Z1009⟩,⟨Z1796,(R Z6528 u89 89),Z1796,Z1796⟩,⟨(R (R Z2649 u50 50) u51 51),Z7401,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3614⟩⟩,⟨⟨⟨Z175,Z3848,Z175,Z175⟩,⟨Z1191,Z5828,Z1191,Z1191⟩,⟨Z1992,Z6794,Z1992,Z1992⟩,⟨Z2946,(R Z7580 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z353,Z5335,Z353,Z353⟩,⟨(R u32 Z1414 32),Z6132,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,Z7079,Z2189,Z2189⟩,⟨Z3163,(R Z7692 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u75 Z762 75),Z5529,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1581 32),Z6396,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R Z7223 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R Z7797 u105 105),Z3433,Z3433⟩⟩,⟨⟨Z1035,Z5716,Z1035,Z1035⟩,⟨Z1834,Z6572,Z1834,Z1834⟩,⟨(R u49 Z2693 49),(R Z7439 u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3874,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1219 32),Z5855,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,Z6824,Z2019,Z2019⟩,⟨(R (R Z3020 u51 51) u57 57),Z7611,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z5377,Z471,Z471⟩,⟨Z1466,(R (R Z6190 u74 74) u89 89),Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z7110,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R Z7708 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5563,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z6436,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3491,(R Z7829 u105 105),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5747,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1865,Z6628,Z1865,Z1865⟩,⟨(R Z2759 u50 50),(R Z7469 u105 105),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3701⟩⟩,⟨⟨⟨(R u70 Z286 70),Z4903,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u9 Z1266 9),Z5874,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2050 48),Z6844,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3077,(R Z7640 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z591,Z5411,Z591,Z591⟩,⟨Z1508,(R Z6308 u89 89),Z1508,Z1508⟩,⟨(R u112 Z2287 112),Z7133,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7725 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z968,Z5627,Z968,Z968⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6494 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z7266 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3525⟩,⟨⟨Z1128,Z5778,Z1128,Z1128⟩,⟨(R (R Z1923 u97 97) u117 117),Z6680,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2813 u51 51),(R Z7512 u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1138 70),Z5783,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1930,Z6696,Z1930,Z1930⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7517 u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R u70 Z291 70),Z5056,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1314,Z5930,Z1314,Z1314⟩,⟨(R u112 Z2067 112),Z6859,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3092,Z7646,Z3092,Z3092⟩⟩,⟨⟨(R u9 Z631 9),Z5417,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1516,(R Z6322 u105 105),Z1516,Z1516⟩,⟨Z2304,Z7144,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7730 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5637,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6503 u89 89),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R (R Z7273 u74 74) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3559⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3824,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1177,Z5811,Z1177,Z1177⟩,⟨(R u70 Z1969 70),(R (R Z6757 u74 74) u105 105),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2873,(R Z7548 u105 105),Z2873,Z2873⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5288,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1369,Z6012,Z1369,Z1369⟩,⟨Z2146,(R Z7044 u74 74),Z2146,Z2146⟩,⟨(R Z3130 u57 57),(R Z7670 u105 105),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u70 Z705 70),Z5484,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1558 96),Z6365,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2343 u105 105),(R (R Z7204 u74 74) u89 89),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3357,Z7765,Z3357,Z3357⟩⟩,⟨⟨Z1017,Z5692,Z1017,Z1017⟩,⟨(R (R Z1815 u97 97) u115 115),Z6540,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2674,Z7413,Z2674,Z2674⟩,Z3619⟩⟩,⟨⟨⟨Z181,Z3859,Z181,Z181⟩,⟨Z1197,Z5833,Z1197,Z1197⟩,⟨Z2002,(R Z6807 u89 89),Z2002,Z2002⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7587 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u70 Z382 70),Z5360,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u32 Z1426 32),(R Z6144 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2206,Z7086,Z2206,Z2206⟩,⟨Z3180,(R Z7697 u89 89),Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5541,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),(R Z6405 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R Z7230 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3451,Z7808,Z3451,Z3451⟩⟩,⟨⟨Z1040,Z5728,Z1040,Z1040⟩,⟨Z1845,Z6584,Z1845,Z1845⟩,⟨Z2734,(R Z7446 u105 105),Z2734,Z2734⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1236 96),Z5861,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,(R Z6830 u89 89),Z2025,Z2025⟩,⟨(R u121 Z3038 121),(R Z7617 u105 105),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u75 Z548 75),Z5389,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1483,(R Z6204 u74 74),Z1483,Z1483⟩,⟨(R u48 Z2261 48),(R Z7119 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3226,(R (R Z7713 u89 89) u105 105),Z3226,Z3226⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5579,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1651 96),(R Z6452 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R (R Z7247 u74 74) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3500⟩,⟨⟨Z1099,Z5752,Z1099,Z1099⟩,⟨Z1873,(R Z6639 u105 105),Z1873,Z1873⟩,⟨(R Z2786 u114 114),(R Z7490 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z5787,Z1148,Z1148⟩,⟨Z1951,Z6712,Z1951,Z1951⟩,⟨Z2840,(R Z7524 u105 105),Z2840,Z2840⟩⟩,⟨⟨(R u70 Z295 70),Z5164,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1325,Z5950,Z1325,Z1325⟩,⟨(R u112 Z2074 112),(R Z6865 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3105,Z7651,Z3105,Z3105⟩⟩,⟨⟨Z648,Z5430,Z648,Z648⟩,⟨(R u32 Z1530 32),Z6336,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2313,(R Z7154 u105 105),Z2313,Z2313⟩,⟨Z3320,Z7735,Z3320,Z3320⟩⟩,⟨⟨Z992,Z5649,Z992,Z992⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6508 u89 89) u105 105),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2487 112),(R (R Z7277 u74 74) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3578⟩⟩,⟨⟨⟨Z159,Z3828,Z159,Z159⟩,⟨Z1184,Z5815,Z1184,Z1184⟩,⟨Z1978,(R Z6782 u89 89),Z1978,Z1978⟩,⟨Z2890,Z7568,Z2890,Z2890⟩⟩,⟨⟨Z345,Z5308,Z345,Z345⟩,⟨(R Z1385 u11 11),Z6028,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2162,(R Z7050 u74 74),Z2162,Z2162⟩,⟨(R u121 Z3137 121),Z7680,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,Z5501,Z724,Z724⟩,⟨(R u32 Z1574 32),(R Z6373 u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R Z7215 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3390,(R Z7778 u105 105),Z3390,Z3390⟩⟩,⟨⟨Z1022,Z5700,Z1022,Z1022⟩,⟨Z1820,(R Z6544 u105 105),Z1820,Z1820⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7423 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3635⟩⟩,⟨⟨⟨Z186,Z3863,Z186,Z186⟩,⟨(R u32 Z1203 32),Z5845,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2009,Z6813,Z2009,Z2009⟩,⟨(R u121 Z2982 121),Z7593,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5369,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1444 96),Z6160,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,(R Z7096 u89 89),Z2232,Z2232⟩,⟨Z3189,(R Z7701 u89 89),Z3189,Z3189⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5550,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),Z6416,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R Z7235 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,(R Z7819 u105 105),Z3460,Z3460⟩⟩,⟨⟨(R Z1064 u17 17),Z5738,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1850,Z6600,Z1850,Z1850⟩,⟨Z2748,(R Z7454 u105 105),Z2748,Z2748⟩,Z3665⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4795,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u96 Z1244 96),Z5866,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),(R Z6834 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3052,(R Z7633 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5396,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨Z1489,(R Z6216 u74 74),Z1489,Z1489⟩,⟨(R u112 Z2274 112),(R Z7123 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,(R (R Z7717 u89 89) u105 105),Z3234,Z3234⟩⟩,⟨⟨Z936,Z5584,Z936,Z936⟩,⟨(R u96 Z1657 96),(R Z6468 u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),(R (R Z7258 u74 74) u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3512⟩,⟨⟨(R Z1119 u6 6),Z5759,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6652 u105 105),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2795,(R Z7501 u89 89),Z2795,Z2795⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1159,Z5795,Z1159,Z1159⟩,⟨Z1956,(R Z6741 u105 105),Z1956,Z1956⟩,⟨Z2852,(R Z7532 u105 105),Z2852,Z2852⟩⟩,⟨⟨(R u70 Z299 70),Z5189,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨Z1330,(R Z5988 u89 89),Z1330,Z1330⟩,⟨(R u9 Z2090 9),Z6874,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3113,Z7656,Z3113,Z3113⟩⟩,⟨⟨Z660,Z5460,Z660,Z660⟩,⟨(R u32 Z1534 32),Z6352,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,(R Z7189 u74 74),Z2329,Z2329⟩,⟨Z3331,(R Z7741 u105 105),Z3331,Z3331⟩⟩,⟨⟨Z999,Z5668,Z999,Z999⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6516 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R Z7289 u74 74),Z2646,Z2646⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3832,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1188,Z5825,Z1188,Z1188⟩,⟨Z1989,Z6787,Z1989,Z1989⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7577,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨Z349,Z5330,Z349,Z349⟩,⟨Z1404,Z6124,Z1404,Z1404⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7075 u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R u121 Z3150 121),(R Z7689 u89 89),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z748,Z5506,Z748,Z748⟩,⟨(R u32 Z1578 32),Z6384,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R Z7219 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,Z7787,Z3395,Z3395⟩⟩,⟨⟨Z1027,Z5707,Z1027,Z1027⟩,⟨Z1828,Z6560,Z1828,Z1828⟩,⟨(R u49 Z2687 49),(R Z7436 u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3642⟩⟩,⟨⟨⟨Z190,Z3869,Z190,Z190⟩,⟨(R u32 Z1215 32),Z5850,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,Z6820,Z2016,Z2016⟩,⟨Z3006,(R Z7605 u105 105),Z3006,Z3006⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5373,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1456 96),(R Z6180 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2236 u105 105),(R Z7107 u89 89),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3204,(R (R Z7705 u89 89) u105 105),Z3204,Z3204⟩⟩,⟨⟨Z883,Z5560,Z883,Z883⟩,⟨(R u32 Z1642 32),Z6432,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3467,(R Z7824 u105 105),Z3467,Z3467⟩⟩,⟨⟨Z1070,Z5744,Z1070,Z1070⟩,⟨Z1856,Z6616,Z1856,Z1856⟩,⟨(R Z2755 u50 50),Z7459,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3677⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4875,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1255,Z5870,Z1255,Z1255⟩,⟨(R u48 Z2045 48),(R Z6838 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3066,(R Z7637 u89 89),Z3066,Z3066⟩⟩,⟨⟨Z580,Z5408,Z580,Z580⟩,⟨Z1502,Z6296,Z1502,Z1502⟩,⟨(R u112 Z2281 112),(R Z7127 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3261,(R Z7722 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5608,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6484,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z7263 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3519⟩,⟨⟨Z1125,Z5767,Z1125,Z1125⟩,⟨Z1899,Z6668,Z1899,Z1899⟩,⟨(R Z2808 u51 51),Z7506,(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3813,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1164,Z5805,Z1164,Z1164⟩,⟨(R u70 Z1960 70),(R Z6751 u74 74),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2865,Z7542,Z2865,Z2865⟩⟩,⟨⟨Z310,Z5263,Z310,Z310⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6001 u105 105),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2138,(R Z7038 u74 74),Z2138,Z2138⟩,⟨Z3120,Z7666,Z3120,Z3120⟩⟩,⟨⟨(R Z670 u73 73),Z5476,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1548 96),(R Z6360 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,(R (R Z7195 u74 74) u105 105),Z2336,Z2336⟩,⟨Z3339,(R Z7751 u105 105),Z3339,Z3339⟩⟩,⟨⟨Z1010,Z5679,Z1010,Z1010⟩,⟨Z1798,(R Z6532 u89 89),Z1798,Z1798⟩,⟨(R (R Z2650 u50 50) u51 51),Z7402,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3615⟩⟩,⟨⟨⟨Z177,Z3849,Z177,Z177⟩,⟨Z1192,Z5829,Z1192,Z1192⟩,⟨Z1993,(R Z6795 u89 89),Z1993,Z1993⟩,⟨Z2958,(R (R Z7581 u89 89) u105 105),Z2958,Z2958⟩⟩,⟨⟨(R Z374 u6 6),Z5336,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u32 Z1418 32),Z6136,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2192,Z7082,Z2192,Z2192⟩,⟨Z3166,(R Z7693 u89 89),Z3166,Z3166⟩⟩,⟨⟨(R u75 Z763 75),Z5534,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1582 32),Z6398,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R Z7226 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R Z7798 u105 105),Z3434,Z3434⟩⟩,⟨⟨Z1036,Z5720,Z1036,Z1036⟩,⟨Z1837,(R Z6573 u105 105),Z1837,Z1837⟩,⟨(R u49 Z2694 49),(R Z7440 u89 89),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3875,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u32 Z1221 32),Z5856,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2020,Z6825,Z2020,Z2020⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7612 u105 105),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z5380,Z472,Z472⟩,⟨Z1471,(R (R Z6191 u74 74) u89 89),Z1471,Z1471⟩,⟨(R u48 Z2253 48),(R Z7111 u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3222,(R Z7709 u89 89),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5564,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z6440,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),(R (R Z7243 u74 74) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3493,(R Z7831 u105 105),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5748,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1866,(R Z6632 u105 105),Z1866,Z1866⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7470 u105 105),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3703⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5001,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5906,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R Z6849 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3078,(R Z7641 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u75 Z600 75),Z5413,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1512,Z6309,Z1512,Z1512⟩,⟨Z2292,Z7134,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7726 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z979,Z5628,Z979,Z979⟩,⟨Z1749,(R Z6496 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2476 112),(R Z7267 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3527⟩,⟨⟨(R u70 Z1129 70),Z5779,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1924,Z6684,Z1924,Z1924⟩,⟨Z2821,(R Z7513 u89 89),Z2821,Z2821⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3767,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u70 Z1140 70),Z5784,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1932,Z6700,Z1932,Z1932⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7518 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R u70 Z292 70),Z5137,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1315,Z5934,Z1315,Z1315⟩,⟨(R u112 Z2070 112),Z6862,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3093,Z7647,Z3093,Z3093⟩⟩,⟨⟨Z634,Z5423,Z634,Z634⟩,⟨(R u32 Z1520 32),(R Z6324 u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2306,Z7151,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7731 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z989,Z5643,Z989,Z989⟩,⟨(R Z1760 u97 97),(R Z6504 u89 89),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z7274 u74 74) u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1178,Z5812,Z1178,Z1178⟩,⟨(R u70 Z1970 70),(R Z6761 u74 74),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2878,(R Z7549 u105 105),Z2878,Z2878⟩⟩,⟨⟨Z332,Z5291,Z332,Z332⟩,⟨Z1371,Z6016,Z1371,Z1371⟩,⟨Z2153,(R (R Z7046 u74 74) u105 105),Z2153,Z2153⟩,⟨(R Z3131 u57 57),(R Z7671 u105 105),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u70 Z706 70),Z5486,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1559 96),Z6367,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2344 u105 105),(R Z7206 u74 74),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3359,Z7775,Z3359,Z3359⟩⟩,⟨⟨Z1018,Z5694,Z1018,Z1018⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6541 u105 105),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7416 u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3620⟩⟩,⟨⟨⟨Z183,Z3860,Z183,Z183⟩,⟨Z1198,Z5834,Z1198,Z1198⟩,⟨Z2004,Z6808,Z2004,Z2004⟩,⟨(R (R Z2968 u50 50) u57 57),Z7588,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u70 Z383 70),Z5362,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u32 Z1431 32),Z6148,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2211 u11 11),(R Z7088 u105 105),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3181,(R (R Z7698 u89 89) u105 105),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5543,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),(R Z6408 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R (R Z7231 u74 74) u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3452,Z7811,Z3452,Z3452⟩⟩,⟨⟨Z1041,Z5730,Z1041,Z1041⟩,⟨Z1846,Z6588,Z1846,Z1846⟩,⟨Z2742,Z7447,Z2742,Z2742⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3882,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1238 96),Z5862,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2027,(R Z6831 u89 89),Z2027,Z2027⟩,⟨(R u121 Z3041 121),Z7622,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u75 Z556 75),Z5391,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨Z1484,(R (R Z6206 u74 74) u105 105),Z1484,Z1484⟩,⟨Z2266,(R Z7120 u89 89),Z2266,Z2266⟩,⟨Z3228,(R (R Z7714 u89 89) u105 105),Z3228,Z3228⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5581,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z6456,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R (R Z7250 u74 74) u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3501⟩,⟨⟨Z1102,Z5753,Z1102,Z1102⟩,⟨Z1874,(R Z6640 u105 105),Z1874,Z1874⟩,⟨Z2787,Z7491,Z2787,Z2787⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3774,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1149,Z5788,Z1149,Z1149⟩,⟨Z1953,(R Z6731 u74 74),Z1953,Z1953⟩,⟨Z2841,Z7525,Z2841,Z2841⟩⟩,⟨⟨(R u70 Z296 70),Z5183,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1327,(R Z5964 u74 74),Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R Z6866 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3107,Z7652,Z3107,Z3107⟩⟩,⟨⟨Z652,Z5439,Z652,Z652⟩,⟨(R u32 Z1531 32),Z6337,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,(R Z7155 u105 105),Z2314,Z2314⟩,⟨Z3322,Z7736,Z3322,Z3322⟩⟩,⟨⟨Z993,Z5652,Z993,Z993⟩,⟨Z1765,(R Z6509 u89 89),Z1765,Z1765⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7280 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3589⟩⟩,⟨⟨⟨Z160,Z3829,Z160,Z160⟩,⟨Z1185,Z5816,Z1185,Z1185⟩,⟨Z1981,Z6783,Z1981,Z1981⟩,⟨Z2891,(R Z7571 u105 105),Z2891,Z2891⟩⟩,⟨⟨Z346,Z5309,Z346,Z346⟩,⟨(R u75 Z1394 75),(R Z6104 u74 74),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2176,(R Z7071 u89 89),Z2176,Z2176⟩,⟨(R u121 Z3138 121),Z7681,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z739,Z5502,Z739,Z739⟩,⟨(R u32 Z1575 32),(R Z6375 u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),(R (R Z7216 u74 74) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,(R Z7779 u105 105),Z3392,Z3392⟩⟩,⟨⟨Z1023,Z5702,Z1023,Z1023⟩,⟨Z1821,Z6548,Z1821,Z1821⟩,⟨(R Z2680 u114 114),(R Z7427 u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3637⟩⟩,⟨⟨⟨Z187,Z3864,Z187,Z187⟩,⟨(R u32 Z1206 32),Z5847,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z6814,Z2010,Z2010⟩,⟨(R Z2998 u114 114),(R Z7598 u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5370,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1445 96),Z6164,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2233 75),Z7097,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3192,(R Z7702 u89 89),Z3192,Z3192⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5554,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),Z6420,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R Z7236 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3462,(R Z7820 u105 105),Z3462,Z3462⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5741,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1852,(R Z6604 u105 105),Z1852,Z1852⟩,⟨Z2749,Z7455,Z2749,Z2749⟩,Z3668⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4848,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u96 Z1245 96),Z5867,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R Z6835 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3054,(R Z7634 u89 89),Z3054,Z3054⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5404,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨Z1490,(R Z6220 u74 74),Z1490,Z1490⟩,⟨(R u112 Z2275 112),(R Z7124 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3235,(R Z7718 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z941,Z5585,Z941,Z941⟩,⟨(R u96 Z1658 96),Z6472,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z7260 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3514⟩,⟨⟨(R Z1121 u6 6),Z5760,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6656,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2796,Z7502,Z2796,Z2796⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3799,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1160,Z5799,Z1160,Z1160⟩,⟨(R u70 Z1957 70),Z6744,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2853,Z7533,Z2853,Z2853⟩⟩,⟨⟨Z300,Z5192,Z300,Z300⟩,⟨Z1333,Z5992,Z1333,Z1333⟩,⟨(R u9 Z2096 9),Z6877,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3114,Z7659,Z3114,Z3114⟩⟩,⟨⟨(R Z665 u73 73),Z5463,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1535 32),Z6356,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2330,(R (R Z7191 u74 74) u89 89),Z2330,Z2330⟩,⟨Z3333,(R Z7748 u105 105),Z3333,Z3333⟩⟩,⟨⟨Z1002,Z5669,Z1002,Z1002⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6520 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2647,Z7398,Z2647,Z2647⟩,Z3596⟩⟩,⟨⟨⟨Z173,Z3842,Z173,Z173⟩,⟨Z1189,Z5826,Z1189,Z1189⟩,⟨Z1990,Z6789,Z1990,Z1990⟩,⟨(R u121 (R u113 Z2930 113) 121),(R Z7578 u89 89),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨Z351,Z5332,Z351,Z351⟩,⟨(R u75 Z1406 75),(R Z6128 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R (R Z2185 u74 74) u105 105),Z7076,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨(R Z3155 u117 117),(R (R Z7690 u89 89) u105 105),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z749 u11 11),Z5508,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1579 32),Z6388,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),(R (R Z7220 u74 74) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,Z7791,Z3397,Z3397⟩⟩,⟨⟨Z1029,Z5712,Z1029,Z1029⟩,⟨Z1831,Z6564,Z1831,Z1831⟩,⟨(R u49 Z2688 49),(R (R Z7437 u89 89) u105 105),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3644⟩⟩,⟨⟨⟨Z191,Z3870,Z191,Z191⟩,⟨(R u32 Z1216 32),Z5852,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,(R Z6822 u105 105),Z2017,Z2017⟩,⟨Z3009,Z7607,Z3009,Z3009⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5374,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1457 96),(R Z6184 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z7108,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3207,(R Z7706 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5561,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z6433,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3488,(R Z7826 u105 105),Z3488,Z3488⟩⟩,⟨⟨Z1071,Z5745,Z1071,Z1071⟩,⟨Z1858,Z6620,Z1858,Z1858⟩,⟨(R Z2756 u50 50),(R Z7461 u105 105),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3680⟩⟩,⟨⟨⟨(R u70 Z284 70),Z4882,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u9 Z1257 9),Z5871,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2047 48),(R Z6841 u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3067,(R Z7638 u89 89),Z3067,Z3067⟩⟩,⟨⟨(R Z588 u11 11),Z5409,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1506,Z6300,Z1506,Z1506⟩,⟨(R u112 Z2285 112),Z7128,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3262,(R Z7723 u89 89),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5618,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6488,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7264 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3521⟩,⟨⟨Z1126,Z5775,Z1126,Z1126⟩,⟨(R (R Z1920 u97 97) u117 117),Z6672,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R Z2809 u51 51),Z7507,(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5807,Z1167,Z1167⟩,⟨(R u70 Z1963 70),(R Z6752 u74 74),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2866,Z7545,Z2866,Z2866⟩⟩,⟨⟨Z320,Z5266,Z320,Z320⟩,⟨(R Z1359 u74 74),(R Z6003 u105 105),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2141,(R Z7040 u74 74),Z2141,Z2141⟩,⟨Z3121,(R Z7667 u105 105),Z3121,Z3121⟩⟩,⟨⟨Z694,Z5478,Z694,Z694⟩,⟨(R u96 Z1549 96),Z6361,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2337,(R Z7196 u74 74),Z2337,Z2337⟩,⟨Z3341,(R Z7752 u105 105),Z3341,Z3341⟩⟩,⟨⟨Z1014,Z5681,Z1014,Z1014⟩,⟨Z1800,Z6533,Z1800,Z1800⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7404 u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3616⟩⟩,⟨⟨⟨Z178,Z3852,Z178,Z178⟩,⟨Z1193,Z5830,Z1193,Z1193⟩,⟨Z1994,Z6796,Z1994,Z1994⟩,⟨Z2959,(R Z7582 u89 89),Z2959,Z2959⟩⟩,⟨⟨(R Z377 u6 6),Z5337,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1420 32),Z6140,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2197,Z7083,Z2197,Z2197⟩,⟨Z3167,(R Z7694 u89 89),Z3167,Z3167⟩⟩,⟨⟨Z765,Z5537,Z765,Z765⟩,⟨(R u96 Z1599 96),Z6400,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R (R Z7227 u74 74) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3436,(R Z7799 u105 105),Z3436,Z3436⟩⟩,⟨⟨Z1037,Z5723,Z1037,Z1037⟩,⟨Z1840,(R Z6575 u105 105),Z1840,Z1840⟩,⟨(R u49 Z2698 49),(R Z7441 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3876,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1229 96),Z5857,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z6826,Z2021,Z2021⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7613 u105 105),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z5381,Z475,Z475⟩,⟨Z1477,(R (R Z6192 u74 74) u89 89),Z1477,Z1477⟩,⟨(R u48 Z2254 48),Z7114,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3223,(R Z7710 u89 89),Z3223,Z3223⟩⟩,⟨⟨Z920,Z5565,Z920,Z920⟩,⟨(R u96 Z1648 96),Z6444,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,Z7845,Z3495,Z3495⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5749,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1869,(R Z6636 u105 105),Z1869,Z1869⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7471 u105 105),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3704⟩⟩,⟨⟨⟨(R u70 Z288 70),Z5028,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1307,Z5914,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z6852,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3080,(R Z7642 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u75 Z601 75),Z5414,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R Z1513 u89 89),Z6311,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2295,Z7136,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7727 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5634,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1751,(R Z6497 u89 89),Z1751,Z1751⟩,⟨(R u112 Z2477 112),(R Z7268 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3528⟩,⟨⟨Z1130,Z5780,Z1130,Z1130⟩,⟨Z1925,Z6688,Z1925,Z1925⟩,⟨Z2823,(R Z7514 u89 89),Z2823,Z2823⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33033 ok33033)
