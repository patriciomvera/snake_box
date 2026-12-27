import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s16250 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1319028) (lf 90117) (lf 90117)) (lf 65424767508503) (lf 14832853197) (lf 3227987)) (node (node (lf 5570224147) (lf 8781596016378737475604) (lf 5570224147) (lf 5570224147)) (lf 12685107357) (lf 16846250155) (lf 7600815246673852039192)) (node (node (lf 1351717) (lf 11946328114) (lf 1351717) (lf 1351717)) (lf 120410416455883) (lf 9372063017957968232630) (lf 6346436651858344083484)) (node (lf 8707709976289488486540) (lf 118761551708308) (lf 3383707) (lf 8043618178033072422952))) (node (node (node (lf 108862792450184) (lf 130851011411976) (lf 108862792450184) (lf 108862792450184)) (lf 9076653869361651925142) (lf 17114587355) (lf 3285391)) (node (node (lf 47830836387863) (lf 7748542320551616135190) (lf 47830836387863) (lf 47830836387863)) (lf 12819325103) (lf 69826572574799) (lf 7527055291976643887128)) (node (node (lf 11745435815) (lf 13556940874) (lf 11745435815) (lf 11745435815)) (lf 990906280989769868) (lf 140204578660539) (lf 6346436652957855711262)) (node (lf 1071961176731410602) (lf 135804116164807) (lf 3326231) (lf 7527172397661583638574))) (node (node (node (lf 5033517067) (lf 93467883945996) (lf 5033517067) (lf 5033517067)) (lf 16711622825) (lf 1777873) (lf 3277179)) (node (node (lf 7969822190145161576584) (lf 137449960325156) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548473) (lf 132507192107185) (lf 7896026202248525037592)) (node (node (lf 792726454291169416) (lf 135255768875116) (lf 792726454291169416) (lf 792726454291169416)) (lf 1071978771065200838) (lf 140204578889967) (lf 7379535385880762466334)) (node (lf 1378131176279400466) (lf 14564368585) (lf 3309867) (lf 7896107283534492270646))) (node (node (node (lf 3154370571) (lf 9076536755975767752724) (lf 3154370571) (lf 3154370571)) (lf 138001260109995) (lf 16577781959) (lf 7526983234382605828120)) (node (node (lf 12684861581) (lf 108863060230186) (lf 12684861581) (lf 12684861581)) (lf 127008023109831) (lf 68727329169461) (lf 9371846792941266337816)) (node (lf 24741897609229) (lf 1728595) (lf 2105585) (lf 7822230227550390878248)) (node (lf 93091568025198314593222676) (lf 138003676356811) (lf 3408193) (lf 1157515273583230988)))) (node (node (node (node (lf 872488965) (lf 7748299118475156291592) (lf 872488965) (lf 872488965)) (lf 65424633258007) (lf 16980353237) (lf 3391829)) (node (node (lf 46732801122309) (lf 91269531746326) (lf 46732801122309) (lf 46732801122309)) (lf 16980091061) (lf 7584194605) (lf 8855193843688383250456)) (node (node (lf 99517413531813) (lf 1071954575231877170) (lf 99517413531813) (lf 99517413531813)) (lf 128657491869899) (lf 66528440393833) (lf 7379454319987958022172)) (node (lf 3154468903) (lf 48934106587159) (lf 3178765) (lf 9298059825442386935848))) (node (node (node (lf 40133315338245) (lf 7748524298456525225992) (lf 40133315338245) (lf 40133315338245)) (lf 1515577) (lf 14967038111) (lf 3457393)) (node (node (lf 10256632915856673923090) (lf 7453232293481722200100) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12819292319) (lf 140203773485263) (lf 8043564126041450856472)) (node (node (lf 1035927981531660455) (lf 129756465823826) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 5302214727) (lf 9372081034554964132026) (lf 6862945487022662680606)) (node (lf 11879702701) (lf 9076798002144061571222) (lf 3473693) (lf 8043681231726390607918))) (node (node (node (lf 81000834017446539126980612) (lf 111060070252556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 34638576115755) (lf 1990887) (lf 5829873772398985314328)) (node (node (lf 12483543196) (lf 97867675353126) (lf 12483543196) (lf 12483543196)) (lf 9445588753034933305504) (lf 16577880275) (lf 9371765728147973521432)) (node (node (lf 32438747504683) (lf 137454926381166) (lf 32438747504683) (lf 32438747504683)) (lf 7583965201) (lf 9445881521099734106302) (lf 8043681222930297585694)) (node (lf 133602945179827) (lf 14564270233) (lf 3457325) (lf 7822320309438543102010))) (node (node (node (lf 1216014783430656010) (lf 7748434233061047418900) (lf 1216014783430656010) (lf 1216014783430656010)) (lf 1548349) (lf 7584161865) (lf 8043492068447412797464)) (node (node (lf 1302559) (lf 129753781469226) (lf 1302559) (lf 1302559)) (lf 1646665) (lf 69827109511223) (lf 8043708241229526974488)) (node (lf 97318390292645) (lf 1522266157846519826) (lf 3227907) (lf 9371756729744811786280)) (node (lf 99517816152213) (lf 14698569931) (lf 3227975) (lf 17248124940)))) (node (node (node (node (lf 2483134469) (lf 91268592222216) (lf 2483134469) (lf 2483134469)) (lf 135802102669479) (lf 16980353181) (lf 3318163)) (node (node (lf 117108525703317) (lf 115458787917846) (lf 117108525703317) (lf 117108525703317)) (lf 1564735) (lf 139104396091597) (lf 6420241640352802766872)) (node (node (lf 12081004709) (lf 13288407110) (lf 12081004709) (lf 12081004709)) (lf 130306155323595) (lf 1153058410315055288) (lf 9297915703657241051164)) (node (lf 7449468967) (lf 47834326425623) (lf 3244303) (lf 8043744278822639026216))) (node (node (node (lf 9740205152083120300036) (lf 81373255860236) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 12416639157) (lf 1056861) (lf 3277175)) (node (node (lf 12282224791) (lf 7453286336677250744356) (lf 12282224791) (lf 12282224791)) (lf 17114325151) (lf 9372026984762366017710) (lf 7379508360984463310872)) (node (node (lf 57727112241161) (lf 137453047332946) (lf 57727112241161) (lf 57727112241161)) (lf 131405666967755) (lf 1153060609606910140) (lf 7895963155152276619294)) (node (lf 11879686313) (lf 1777753) (lf 3211559) (lf 9298086850338686091310))) (node (node (node (lf 112160656195725) (lf 130851279847436) (lf 112160656195725) (lf 112160656195725)) (lf 138001394393267) (lf 958569) (lf 7600761203478323494936)) (node (node (lf 14631256222) (lf 130853024677926) (lf 14631256222) (lf 14631256222)) (lf 179226167279687) (lf 16309182643) (lf 7527172385566955733016)) (node (node (lf 1342104577880973322) (lf 108859436630086) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 14027448465) (lf 2105473) (lf 6641611585233067819048)) (node (lf 133053122248883) (lf 51133398278219) (lf 3277107) (lf 9298059835337991585850))) (node (node (node (lf 3288473609) (lf 9932963860) (lf 3288473609) (lf 3288473609)) (lf 4094074925) (lf 16040960235) (lf 9371657641756916432920)) (node (node (lf 14966841503) (lf 7453376411968333201450) (lf 14966841503) (lf 14966841503)) (lf 114362699792520) (lf 1684415537855774774) (lf 9371873814539030609944)) (node (lf 130303739125925) (lf 133055538430163) (lf 3318163) (lf 7896026211044618059816)) (node (lf 846777897163571364) (lf 6241869909) (lf 3244363) (lf 1157515274120101908)))) (node (node (node (node (lf 1630345) (lf 111059801817096) (lf 1630345) (lf 1630345)) (lf 135801968418983) (lf 6376087583) (lf 3514795)) (node (node (lf 116560313385109) (lf 10067279894) (lf 116560313385109) (lf 116560313385109)) (lf 8523341879) (lf 1080994218401956012) (lf 6641611576436974796824)) (node (node (lf 161631296618535) (lf 115462277578826) (lf 161631296618535) (lf 161631296618535)) (lf 130305886871693) (lf 69827377979451) (lf 7379517370382741323804)) (node (lf 131404458746023) (lf 119311441748167) (lf 3293461) (lf 7822320301741961707564))) (node (node (node (lf 2885787659) (lf 7453223273088327909388) (lf 2885787659) (lf 2885787659)) (lf 12416622761) (lf 1827025) (lf 3424633)) (node (node (lf 1253401) (lf 129753378816036) (lf 1253401) (lf 1253401)) (lf 1564857) (lf 9372022478413690945710) (lf 7379517368183718068248)) (node (node (lf 92919941079177) (lf 16509747304) (lf 92919941079177) (lf 92919941079177)) (lf 131406606491847) (lf 69827243729007) (lf 7379481342685233922078)) (node (lf 16174686353) (lf 14564384981) (lf 3326247) (lf 7896107282434980642868))) (node (node (node (lf 5301739531) (lf 7748542315054057996300) (lf 5301739531) (lf 5301739531)) (lf 138001528610995) (lf 958501) (lf 6641539518842936737816)) (node (node (lf 85837127663781805736230924) (lf 97867943788586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 13893181639) (lf 68727597867061) (lf 8043681219631762702360)) (node (node (lf 128654538801323) (lf 945866980207509578) (lf 128654538801323) (lf 128654538801323)) (lf 16174948553) (lf 1056881) (lf 7895990182247599030312)) (node (lf 29140480991253) (lf 14832853203) (lf 3424565) (lf 725160913262510092))) (node (node (node (lf 1543675923) (lf 135249863294996) (lf 1543675923) (lf 1543675923)) (lf 8389107757) (lf 16846282987) (lf 6715371531134182948888)) (node (node (lf 1319071) (lf 115460666966066) (lf 1319071) (lf 1319071)) (lf 1663051) (lf 140204310323383) (lf 9371909843336049639448)) (node (lf 103915460010125) (lf 12544308438262711230484) (lf 3449251) (lf 7379535391378320605224)) (node (lf 846777897163456660) (lf 8389369941) (lf 3375437) (lf 11007172644))))) (node (node (node (node (node (lf 155653) (lf 2105460) (lf 155653) (lf 155653)) (lf 34638307680279) (lf 16980353243) (lf 3277139)) (node (node (lf 5570453523) (lf 9224480003735157653524) (lf 5570453523) (lf 5570453523)) (lf 16980091067) (lf 15772246187) (lf 7822176175558769311768)) (node (node (lf 2751766533) (lf 135251876560946) (lf 2751766533) (lf 2751766533)) (lf 119860593524939) (lf 9150697582724241866934) (lf 6420223628153316507676)) (node (lf 8707709976289488437388) (lf 120960574963860) (lf 3178761) (lf 7822320299542938452008))) (node (node (node (lf 1122313) (lf 9127755784) (lf 1122313) (lf 1122313)) (lf 9076626847213796245654) (lf 14967070879) (lf 3309935)) (node (node (lf 47832447000599) (lf 9076707893861119770646) (lf 47832447000599) (lf 47832447000599)) (lf 12819325087) (lf 69826572574767) (lf 7600842268271616311320)) (node (node (lf 127005338443943) (lf 135253487173706) (lf 127005338443943) (lf 127005338443943)) (lf 1062970472298815628) (lf 9372081034555501134042) (lf 6420223629252828135454)) (node (lf 1071961176731410598) (lf 118211661586583) (lf 3375389) (lf 7600959373956556062766))) (node (node (node (lf 1155085) (lf 7453250294686092181516) (lf 1155085) (lf 1155085)) (lf 16711622809) (lf 2105561) (lf 3416479)) (node (node (lf 12550660253) (lf 8781559996377811468324) (lf 12550660253) (lf 12550660253)) (lf 1548465) (lf 1153054011731607728) (lf 8043600154838469885976)) (node (node (lf 828759099802173576) (lf 137454792163436) (lf 828759099802173576) (lf 828759099802173576)) (lf 1071978770998051014) (lf 140204578889951) (lf 7600959365160463040542)) (node (lf 1378133375302656018) (lf 16711885013) (lf 3326251) (lf 8043681236124437119030))) (node (node (node (lf 5301985291) (lf 91269397528596) (lf 5301985291) (lf 5301985291)) (lf 16845856947) (lf 16577781927) (lf 7600770210677578252312)) (node (node (lf 14832345229) (lf 111062083518506) (lf 14832345229) (lf 14832345229)) (lf 14430101703) (lf 7852433461) (lf 7600977376260437671960)) (node (lf 59926403964941) (lf 50033618231379) (lf 3162371) (lf 7896017203845363302440)) (node (lf 101716973740197) (lf 14967070923) (lf 3473729) (lf 9395511308)))) (node (node (node (node (lf 1409359877) (lf 82472499068936) (lf 1409359877) (lf 1409359877)) (lf 65425170161687) (lf 14832803997) (lf 3424597)) (node (node (lf 83417800140907063963435012) (lf 93468555034646) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12684992669) (lf 62129722466349) (lf 9150341748868272947224)) (node (node (lf 98967590600869) (lf 8781713126461723738162) (lf 98967590600869) (lf 98967590600869)) (lf 1679437) (lf 113643749955258445950812216) (lf 7600815248872875294748)) (node (lf 61026049810471) (lf 52232641470535) (lf 3244301) (lf 7822347321140702724136))) (node (node (node (lf 40133852209157) (lf 8781596009781667708936) (lf 40133852209157) (lf 40133852209157)) (lf 3825655861) (lf 17114587343) (lf 3482023)) (node (node (lf 10256777031044749778962) (lf 93469494558756) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 17114325175) (lf 131407411798191) (lf 9150368770466037219352)) (node (node (lf 1384489) (lf 130855977467986) (lf 1384489) (lf 1384489)) (lf 7449731147) (lf 9298289549712696230074) (lf 7379454321087469649950)) (node (lf 11879702697) (lf 9076770979996205891734) (lf 3490077) (lf 9150485876150976970798))) (node (node (node (lf 81000834017453136196747268) (lf 115458116829196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 67623924949035) (lf 1990891) (lf 6198808653873847435288)) (node (node (lf 14631026844) (lf 111061815083046) (lf 14631026844) (lf 14631026844)) (lf 1630279) (lf 16577880243) (lf 7379535382582227583000)) (node (node (lf 1342104577880981547) (lf 16509747316) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14027448525) (lf 9445881521099733975230) (lf 9150485867354883948574)) (node (lf 133603213615283) (lf 16711884953) (lf 3506477) (lf 7896107285733515526202))) (node (node (node (lf 1216014783430770698) (lf 108861583835156) (lf 1216014783430770698) (lf 1216014783430770698)) (lf 4094124085) (lf 8121032777) (lf 8855148807692109463576)) (node (node (lf 4228112407) (lf 130853293113386) (lf 4228112407) (lf 4228112407)) (lf 57730333745223) (lf 66528440148023) (lf 8855364980474223640600)) (node (lf 97318390292621) (lf 120410953392339) (lf 3252619) (lf 7379517376979811090472)) (node (lf 101716973625493) (lf 16846119123) (lf 3293511) (lf 1107974028415385612)))) (node (node (node (node (lf 2483200005) (lf 93467615510536) (lf 2483200005) (lf 2483200005)) (lf 105015642841255) (lf 1826911) (lf 3375457)) (node (node (lf 117110136348821) (lf 10067181590) (lf 117110136348821) (lf 117110136348821)) (lf 4228341815) (lf 139104396091565) (lf 7379472332187444281368)) (node (node (lf 1368103) (lf 129755660517446) (lf 1368103) (lf 1368103)) (lf 114912724082829) (lf 140754200232120) (lf 9371702679952213475356)) (node (lf 131403519221931) (lf 65426781003799) (lf 3293455) (lf 9150548923247225389096))) (node (node (node (lf 9740205152083657170948) (lf 9076464693983683182604) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12416639145) (lf 106390194915959185433296928) (lf 3309943)) (node (node (lf 14429708439) (lf 108862657576996) (lf 14429708439) (lf 14429708439)) (lf 9371806279240076607646) (lf 8855513644349823500462) (lf 7600869289869380583448)) (node (node (lf 57727112224777) (lf 15838576744) (lf 57727112224777) (lf 57727112224777)) (lf 131405666967751) (lf 1153060609606779068) (lf 8043537107742221467678)) (node (lf 11879686289) (lf 5973401685) (lf 3227943) (lf 7379517383576880857140))) (node (node (node (lf 112161729937549) (lf 9396191244) (lf 112161729937549) (lf 112161729937549)) (lf 16845873339) (lf 860197) (lf 6198817661073102192664)) (node (node (lf 1286173) (lf 11141021734) (lf 1286173) (lf 1286173)) (lf 179226167328839) (lf 1126035163082014898) (lf 7600959361861928157208)) (node (node (lf 102816082665643) (lf 9224444002425929318470) (lf 102816082665643) (lf 102816082665643)) (lf 14027432137) (lf 1056895) (lf 6715398561528040243240)) (node (lf 133053390684339) (lf 67626072694859) (lf 3309875) (lf 9150539933640156676168))) (node (node (node (lf 5435957257) (lf 129752305074196) (lf 5435957257) (lf 5435957257)) (lf 4094074909) (lf 16846266603) (lf 6346436649659320827928)) (node (node (lf 999903581619609750) (lf 7748542331546732412970) (lf 999903581619609750) (lf 999903581619609750)) (lf 118760746303624) (lf 140204310421719) (lf 7896161310237346398232)) (node (lf 130303739125901) (lf 133055538446547) (lf 3326211) (lf 8043600163634562908200)) (node (lf 846777897163571348) (lf 6241869901) (lf 3260747) (lf 10805739540)))) (node (node (node (node (lf 1368215) (lf 115457848393736) (lf 1368215) (lf 1368215)) (lf 135801968418967) (lf 8523604047) (lf 3211631)) (node (node (lf 116560313417877) (lf 135249997512726) (lf 116560313417877) (lf 116560313417877)) (lf 8523341871) (lf 1135037413930401964) (lf 6715398552731947221016)) (node (node (lf 161631833489447) (lf 13556842570) (lf 161631833489447) (lf 161631833489447)) (lf 130306155323533) (lf 69827243499579) (lf 7379535384781250838556)) (node (lf 855780697969082534) (lf 119311441748119) (lf 3211543) (lf 7896107278036934131756))) (node (node (node (lf 5033271307) (lf 738667312487628812) (lf 5033271307) (lf 5033271307)) (lf 12416622745) (lf 2105567) (lf 3187075)) (node (node (lf 13745439023113) (lf 130852890460196) (lf 13745439023113) (lf 13745439023113)) (lf 1564849) (lf 1974385) (lf 7527091320773662916632)) (node (node (lf 97318121808009) (lf 16778215528) (lf 97318121808009) (lf 97318121808009)) (lf 999913480378728646) (lf 115457138711704186634616894) (lf 6715425577628246376478)) (node (lf 1466419) (lf 14564384969) (lf 3195179) (lf 8043681235024925491252))) (node (node (node (lf 3154370577) (lf 82473304375316) (lf 3154370577) (lf 3154370577)) (lf 138001528610987) (lf 16577847527) (lf 6715326495137909162008)) (node (node (lf 10537312397) (lf 801734199140040746) (lf 10537312397) (lf 10537312397)) (lf 127008023060679) (lf 8121131093) (lf 8855337958876459368472)) (node (node (lf 128655344107691) (lf 1062960569982451786) (lf 128655344107691) (lf 128655344107691)) (lf 14027399313) (lf 2105599) (lf 6715425583125804515368)) (node (lf 64324987412517) (lf 138003542139083) (lf 3359035) (lf 666609719321985036))) (node (node (node (lf 3422724115) (lf 137448886583316) (lf 3422724115) (lf 3422724115)) (lf 8389107741) (lf 16040943819) (lf 6862945483724127797272)) (node (node (lf 1319069) (lf 11946229810) (lf 1319069) (lf 1319069)) (lf 1486230763086635018) (lf 140204310192311) (lf 9298140881439586730008)) (node (lf 130304812884133) (lf 119311307530389) (lf 3482023) (lf 7600896320263237877800)) (node (lf 1499191) (lf 6241820701) (lf 3391821) (lf 17248321572))))) (node (node (node (node (node (lf 155659) (lf 76974940848136) (lf 155659) (lf 155659)) (lf 30239992635415) (lf 14832853149) (lf 3293523)) (node (node (lf 29138736029701) (lf 90170020102166) (lf 29138736029701) (lf 29138736029701)) (lf 12685058221) (lf 1941613) (lf 7895963151853741735960)) (node (node (lf 3020201989) (lf 137450899849266) (lf 3020201989) (lf 3020201989)) (lf 128656686547147) (lf 9372063017957162926262) (lf 6641584557038233780252)) (node (lf 1433647) (lf 120960776315028) (lf 3211529) (lf 7896107275837910876200))) (node (node (node (lf 13745036271621) (lf 135249057988616) (lf 13745036271621) (lf 13745036271621)) (lf 9076653869361651826838) (lf 14967038159) (lf 3342703)) (node (node (lf 30238650327059) (lf 8781596017478249103382) (lf 30238650327059) (lf 30238650327059)) (lf 17114325179) (lf 1648379043718479918) (lf 7822203197156533583896)) (node (node (lf 12282306727) (lf 137452510462026) (lf 12282306727) (lf 12282306727)) (lf 1695823) (lf 9372081034555501134010) (lf 6641584558137745408030)) (node (lf 1071961176664260774) (lf 135804116164759) (lf 3391773) (lf 7822320302841473335342))) (node (node (node (lf 42334217674757) (lf 97865930522636) (lf 42334217674757) (lf 42334217674757)) (lf 1531963) (lf 9445732885817342951584) (lf 3359103)) (node (node (lf 14698143901) (lf 9224480012531250675748) (lf 14698143901) (lf 14698143901)) (lf 1515697) (lf 1153054011597390000) (lf 9150404799263056248856)) (node (node (lf 828759099802157192) (lf 15972860014) (lf 828759099802157192) (lf 828759099802157192)) (lf 5436465229) (lf 140204578889919) (lf 7822320294045380313118)) (node (lf 1378133375436873746) (lf 14564368537) (lf 3391789) (lf 9150485880549023481910))) (node (node (node (lf 1215997190170869770) (lf 93468420816916) (lf 1215997190170869770) (lf 1215997190170869770)) (lf 16845856939) (lf 15503777959) (lf 7822131139562495524888)) (node (node (lf 121506572181645) (lf 115460130095146) (lf 121506572181645) (lf 121506572181645)) (lf 15503909063) (lf 2023543) (lf 7822347312344609701912)) (node (lf 90671650296583557193433100) (lf 1522263958689046546) (lf 3195139) (lf 8043591156435308150824)) (node (lf 101716973740181) (lf 16846151899) (lf 3506497) (lf 10805673996)))) (node (node (node (node (lf 2483101701) (lf 7748308125674411048968) (lf 2483101701) (lf 2483101701)) (lf 65424633159703) (lf 16980353229) (lf 3359067)) (node (node (lf 83418980840616371454885892) (lf 97866601611286) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16980091053) (lf 7315497005) (lf 9297915701458217795608)) (node (node (lf 11544101029) (lf 111063962566726) (lf 11544101029) (lf 11544101029)) (lf 59928551710733) (lf 113643749955258445145505848) (lf 7895963154052764991516)) (node (lf 4228243499) (lf 52232641470487) (lf 3293453) (lf 9150512894450206359592))) (node (node (node (lf 9740061028098951421956) (lf 6051198665889813790732) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8120639543) (lf 14966972575) (lf 3211639)) (node (node (lf 10256777044238889312274) (lf 7453250307880231714852) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 12819226783) (lf 140203773255855) (lf 9371729699350954491928)) (node (node (lf 22542605918217) (lf 14093811794) (lf 22542605918217) (lf 22542605918217)) (lf 7449731143) (lf 9372076526007534436538) (lf 7600815249972386922526)) (node (lf 11879702673) (lf 9076798002144061472918) (lf 3522847) (lf 9298059828740921819182))) (node (node (node (lf 112711552966797) (lf 9396092940) (lf 112711552966797) (lf 112711552966797)) (lf 11585104751533025091634) (lf 16242262246) (lf 6420169582758764707864)) (node (node (lf 119859250970780) (lf 115459861659686) (lf 119859250970780) (lf 119859250970780)) (lf 47834058006599) (lf 16846315731) (lf 7600896311467144855576)) (node (node (lf 1342097980676988938) (lf 16778215540) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 14027448521) (lf 9445881521099197104318) (lf 7379472340983537303592)) (node (lf 102266796671155) (lf 9150562459341049888920) (lf 3195187) (lf 8043681238323460374586))) (node (node (node (lf 1187857) (lf 111060607123476) (lf 1187857) (lf 1187857)) (lf 4094124077) (lf 7047028777) (lf 9150296712871999160344)) (node (node (lf 6375596055) (lf 11409457194) (lf 6375596055) (lf 6375596055)) (lf 57729259986953) (lf 69826975031351) (lf 9150512885654113337368)) (node (lf 103915460059301) (lf 119861130461395) (lf 3260675) (lf 7600878305864728363048)) (node (lf 103915996881045) (lf 16846119115) (lf 3342663) (lf 1157560353560641548)))) (node (node (node (node (lf 1237129) (lf 97865662087176) (lf 1237129) (lf 1237129)) (lf 105015642841239) (lf 6376087639) (lf 3408225)) (node (node (lf 98966516727957) (lf 129752439291926) (lf 98966516727957) (lf 98966516727957)) (lf 8523341883) (lf 132507057627309) (lf 7600833261072361553944)) (node (node (lf 30239724216359) (lf 13288505414) (lf 30239724216359) (lf 30239724216359)) (lf 130306960629963) (lf 2056315) (lf 7379472334386467536924)) (node (lf 131403519221927) (lf 65427317907479) (lf 3326223) (lf 9372062974519473537064))) (node (node (node (lf 11342585993) (lf 82472767504396) (lf 11342585993) (lf 11342585993)) (lf 12416639129) (lf 1827037) (lf 3342711)) (node (node (lf 14429905047) (lf 111061680865316) (lf 14429905047) (lf 14429905047)) (lf 96718788214909369626001440) (lf 9372026984762365821102) (lf 7896017195049270280216)) (node (node (lf 97318121824421) (lf 15972810856) (lf 97318121824421) (lf 97318121824421)) (lf 122609439695047) (lf 1153060608667254972) (lf 9150341752166807830558)) (node (lf 11879653521) (lf 8120901719) (lf 3260711) (lf 7896026217641687826484))) (node (node (node (lf 112161730035853) (lf 135249326424076) (lf 112161730035853) (lf 112161730035853)) (lf 105015911276715) (lf 958573) (lf 6346391613663047041048)) (node (node (lf 10478020867438799912972) (lf 135251071254566) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 118211393167559) (lf 8389599349) (lf 7822320290746845429784)) (node (node (lf 102266259734699) (lf 945866979402203210) (lf 102266259734699) (lf 102266259734699)) (lf 16174948557) (lf 1056893) (lf 7379481348182792060968)) (node (lf 133053390700723) (lf 12765696389844770185298) (lf 3326259) (lf 9150548940839411433544))) (node (node (node (lf 114908697043081) (lf 130851816718356) (lf 114908697043081) (lf 114908697043081)) (lf 8389107765) (lf 15906726091) (lf 6420223625954293252120)) (node (node (lf 270367) (lf 108863597101106) (lf 270367) (lf 270367)) (lf 972891882211819656) (lf 140204310421687) (lf 8043744270026546003992)) (node (lf 97318390243469) (lf 64327135158293) (lf 3350935) (lf 9150404808059149271080)) (node (lf 828761849185206420) (lf 6241869853) (lf 3293515) (lf 17248190484)))) (node (node (node (node (lf 1630359) (lf 9127657480) (lf 1630359) (lf 1630359)) (lf 135802505322663) (lf 14967070935) (lf 3244399)) (node (node (lf 1237015) (lf 137449020801046) (lf 1237015) (lf 1237015)) (lf 8523341855) (lf 1135039063399170220) (lf 6862972505321892069400)) (node (node (lf 161631833538599) (lf 129755928952906) (lf 161631833538599) (lf 161631833538599)) (lf 130306960629901) (lf 1702428837122097210) (lf 9150485866255372320796)) (node (lf 8781505959783715651750) (lf 135804250415303) (lf 3227927) (lf 9150485875051465343020))) (node (node (node (lf 352267) (lf 9076536751577721241612) (lf 352267) (lf 352267)) (lf 16711622837) (lf 1810649) (lf 3219847)) (node (node (lf 6789122479188201341064) (lf 11006804004) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1564833) (lf 62129856946281) (lf 7600878297068635340824)) (node (node (lf 101716168319113) (lf 130857722298476) (lf 101716168319113) (lf 101716168319113)) (lf 1071971074416656582) (lf 115457138711704186097745982) (lf 7379508364282998194206)) (node (lf 32439284441139) (lf 16711885015) (lf 3244331) (lf 7379535399074901999670))) (node (node (node (lf 5301854225) (lf 7748308132271480815636) (lf 5301854225) (lf 5301854225)) (lf 16845889723) (lf 16040911047) (lf 6862900447727854010392)) (node (node (lf 12684861589) (lf 8781451913285289263146) (lf 12684861589) (lf 12684861589)) (lf 14430052551) (lf 66528305913909) (lf 9150485864056349065240)) (node (node (lf 128655344124075) (lf 115456506396754) (lf 128655344124075) (lf 128655344124075)) (lf 16174948497) (lf 2105597) (lf 7379508369780556333096)) (node (lf 64324987412501) (lf 14832853195) (lf 3350935) (lf 1157506477490077708))) (node (node (node (lf 5570207763) (lf 7748524305053594992660) (lf 5570207763) (lf 5570207763)) (lf 12685107381) (lf 16040943787) (lf 7379454317788934766616)) (node (node (lf 1319065) (lf 129754318340146) (lf 1319065) (lf 1319065)) (lf 1486237360156401674) (lf 9372063017957968363734) (lf 9372062965723380514840)) (node (lf 130303739076749) (lf 121510330785941) (lf 3514795) (lf 7822257249148155150376)) (node (lf 31339772796967) (lf 8389369933) (lf 3490125) (lf 1319016))))) (node (node (node (node (node (lf 141838208024580) (lf 81372987424776) (lf 141838208024580) (lf 141838208024580)) (lf 65424633258023) (lf 14832804045) (lf 3342675)) (node (node (lf 46730922074117) (lf 7453223278585886048278) (lf 46730922074117) (lf 46730922074117)) (lf 12685058205) (lf 7584194637) (lf 8043537104443686584344)) (node (node (lf 3557072901) (lf 891810589734125618) (lf 3557072901) (lf 3557072901)) (lf 128657491853515) (lf 9372058511608756486326) (lf 6715371533333206204444)) (node (lf 26941189349415) (lf 1761367) (lf 3293449) (lf 9150485872852442087464))) (node (node (node (lf 22541129293829) (lf 137448081276936) (lf 22541129293829) (lf 22541129293829)) (lf 9076653868811560468630) (lf 17114587351) (lf 3408241)) (node (node (lf 47832447049751) (lf 91270471270436) (lf 47832447049751) (lf 47832447049751)) (lf 12819292335) (lf 1648386740299874350) (lf 7895990173451506008088)) (node (node (lf 12282355879) (lf 14093713490) (lf 12282355879) (lf 12282355879)) (lf 61028197556295) (lf 9372081034555501002938) (lf 6715371534432717832222)) (node (lf 7583703057) (lf 8191327264458147414166) (lf 3440925) (lf 7896107279136445759534))) (node (node (node (lf 81000833945388945089052676) (lf 108861046964236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 33539064487979) (lf 1925351) (lf 3383707)) (node (node (lf 14698373277) (lf 93469628776486) (lf 14698373277) (lf 14698373277)) (lf 2105529) (lf 16846348531) (lf 9297978751853001097240)) (node (node (lf 1400875) (lf 135255903092846) (lf 1400875) (lf 1400875)) (lf 5436448841) (lf 140204310388927) (lf 7896107270340352737310)) (node (lf 102816619602099) (lf 16711885001) (lf 3440941) (lf 9371846809433940754486))) (node (node (node (lf 1216014782356914186) (lf 97866467393556) (lf 1216014782356914186) (lf 1216014782356914186)) (lf 9224227824150620029098) (lf 1108016365720617126) (lf 7895918115857467949080)) (node (node (lf 8117414157133615890572) (lf 11409358890) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1035945575865450695) (lf 69827109511255) (lf 7896134288639582126104)) (node (lf 90673421238059478307602444) (lf 1522266157712302098) (lf 3219847) (lf 9150395800859894513704)) (node (lf 103915996995749) (lf 138003407855819) (lf 3211591) (lf 9396297740)))) (node (node (node (node (lf 1409392645) (lf 90169080578056) (lf 1409392645) (lf 1409392645)) (lf 135802102669491) (lf 14832738461) (lf 3539291)) (node (node (lf 99516339658901) (lf 111060741341206) (lf 99516339658901) (lf 99516339658901)) (lf 16980091037) (lf 68726792233005) (lf 9371702677753190219800)) (node (node (lf 12080971941) (lf 115462009143366) (lf 12080971941) (lf 12080971941)) (lf 12249124504285802504204) (lf 140754200477880) (lf 9150341751067296202780)) (node (lf 7449468971) (lf 65426781003847) (lf 3211535) (lf 7896161319033439420456))) (node (node (node (lf 9740205143287027277828) (lf 6272559594774731063308) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8120639541) (lf 17114587295) (lf 3252619)) (node (node (lf 10256777044239291965458) (lf 97867541135396) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 17114325167) (lf 9372026984762366017742) (lf 6715425574329711493144)) (node (node (lf 57727112241189) (lf 135254024044626) (lf 57727112241189) (lf 57727112241189)) (lf 114912858300615) (lf 139105067180221) (lf 7822176178857304195102)) (node (lf 16174686383) (lf 9076798001593970114710) (lf 3162407) (lf 9150512897748741242926))) (node (node (node (lf 94568470151309) (lf 129751768203276) (lf 94568470151309) (lf 94568470151309)) (lf 12685107379) (lf 893033) (lf 7379400274593406222360)) (node (node (lf 14631256220) (lf 11140923430) (lf 14631256220) (lf 14631256220)) (lf 179225630408775) (lf 16846315699) (lf 7896044216647034552344)) (node (node (lf 1342104577746755594) (lf 137455463252086) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 16174948559) (lf 9445881518900173848766) (lf 7600833269868454576168)) (node (lf 1089973376620331187) (lf 1794139) (lf 3227955) (lf 9150485882748046737466))) (node (node (node (lf 1140957193) (lf 115458653700116) (lf 1140957193) (lf 1140957193)) (lf 4094124061) (lf 66527500509225) (lf 9297870665461944008728)) (node (node (lf 10551960982613844549654) (lf 135251339690026) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 972891882211819656) (lf 1684412239320891446) (lf 9298086838244058185752)) (node (lf 95119232770189) (lf 133055269994707) (lf 3293443) (lf 7822239234749645635624)) (node (lf 6936804533563976614036) (lf 9224371956933029675210) (lf 3195211) (lf 738678859507204116)))) (node (node (node (node (lf 1368201) (lf 108860778528776) (lf 1368201) (lf 1368201)) (lf 135802505322675) (lf 8523604059) (lf 3440993)) (node (node (lf 116558702772373) (lf 130851950936086) (lf 116558702772373) (lf 116558702772373)) (lf 4228309039) (lf 1135039063399415980) (lf 7895981166252251250712)) (node (node (lf 1324087980348211239) (lf 137452242026566) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 121509793849485) (lf 69827377979483) (lf 7379481341585722294300)) (node (lf 131404458746027) (lf 65426780905495) (lf 3277077) (lf 7379535393577343860780))) (node (node (node (lf 106507) (lf 90169349013516) (lf 106507) (lf 106507)) (lf 16711622839) (lf 1827033) (lf 3408249)) (node (node (lf 963870386419859607) (lf 11006705700) (lf 963870386419859607) (lf 963870386419859607)) (lf 1564861) (lf 9372026984762097385646) (lf 6863008534118911098904)) (node (node (lf 101716168335525) (lf 950376) (lf 101716168335525) (lf 101716168335525)) (lf 131405532717255) (lf 2089087) (lf 7379472335485979164702)) (node (lf 16174686377) (lf 8120901717) (lf 3309863) (lf 7822320306140008218676))) (node (node (node (lf 2080514059) (lf 137448349712396) (lf 2080514059) (lf 2080514059)) (lf 12819325107) (lf 892965) (lf 6420178589958019465240)) (node (node (lf 10478164982626875768844) (lf 137450094542886) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 127007486189767) (lf 68727597867093) (lf 7896107267041817853976)) (node (node (lf 1053944579064430763) (lf 8781596046065551425610) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14027432081) (lf 1056889) (lf 7600842277067709333544)) (node (lf 1482805) (lf 138003542139091) (lf 3391797) (lf 9372062992111659581512))) (node (node (node (lf 936845490254913672) (lf 9933062164) (lf 936845490254913672) (lf 936845490254913672)) (lf 4094009373) (lf 15906726059) (lf 6641584554839210524696)) (node (node (lf 270353) (lf 111062620389426) (lf 270353) (lf 270353)) (lf 118761216090248) (lf 140204310323415) (lf 9150548914451132366872)) (node (lf 130304007577765) (lf 12544200349672429731860) (lf 3416479) (lf 9371765736944066543656)) (node (lf 846776247694688404) (lf 6241820749) (lf 3342667) (lf 1157560354097512468)))) (node (node (node (node (lf 1630375) (lf 129751499767816) (lf 1630375) (lf 1630375)) (lf 7010591510958326464662) (lf 14967070927) (lf 3260783)) (node (node (lf 30238650343447) (lf 7748524306153106620438) (lf 30238650343447) (lf 30238650343447)) (lf 12819325111) (lf 1957999) (lf 7379481339386699038744)) (node (node (lf 100617059377319) (lf 130855440597066) (lf 100617059377319) (lf 100617059377319)) (lf 1062970472298815690) (lf 140204578791643) (lf 9371846795140289593372)) (node (lf 1071953480082866342) (lf 122609976631495) (lf 3277079) (lf 7379508373079091216430))) (node (node (node (lf 614411) (lf 91268860657676) (lf 614411) (lf 614411)) (lf 12416524441) (lf 1810641) (lf 3244411)) (node (node (lf 7969714099905612644488) (lf 135250937036836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 2105535) (lf 111225898279994892218925104) (lf 7822239225953552613400)) (node (node (lf 6789194545579406164104) (lf 15838642284) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1071978771065200842) (lf 115457138711701987074490430) (lf 7896017198347805163550)) (node (lf 11289668611578937106450) (lf 14564384921) (lf 3260715) (lf 7822320307239519846454))) (node (node (node (lf 5301985297) (lf 90169885884436) (lf 5301985297) (lf 5301985297)) (lf 12550824107) (lf 16040911015) (lf 7379409281792660979736)) (node (node (lf 14832345237) (lf 801734199945347114) (lf 14832345237) (lf 14832345237)) (lf 15503794375) (lf 8389566517) (lf 9298059816646293913624)) (node (lf 1417261) (lf 8855378520966094717072) (lf 2105593) (lf 7600869298665473605672)) (node (lf 93089501971846011145191444) (lf 14967070931) (lf 3375425) (lf 738678858970333196))) (node (node (node (lf 3422740499) (lf 7748542319452104507412) (lf 3422740499) (lf 3422740499)) (lf 12685107373) (lf 16846250187) (lf 7527028270378879615000)) (node (node (lf 1319057) (lf 130853829984306) (lf 1319057) (lf 1319057)) (lf 1486237360290619402) (lf 9372063017957968363702) (lf 6198817663272125448220)) (node (lf 6936768500368374268044) (lf 120960776315090) (lf 3547567) (lf 7896044225443127574568)) (node (lf 31339772796951) (lf 14832853205) (lf 3195219) (lf 2105448))))))
set_option maxRecDepth 524288 in
private def p16250 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3413e85328d23027407c80f3085e10ec21b81f1004a1a44383c5130df91a460068009001601c4012809d03e2171434880f90e0e03ca2bec0f70d5a19444ea80d5053207fc2be469181f203cc217842d085210ec21b841301ee09f416481b103561ab432885130d2209dc06a85a30b4a16a42c085770af619142f085c902ca051c38689d5038e088410f826708c6131c27e470d8532275c31482b5031e08b435546918d22017c34a45c583e2009401380730016002400685c48dfb154c2ab86fc8e0f108c06745c5813a03e4079842f0852108c21d8435082603dc2e286770c961a3c343868504e603542a983f50b4616942c085770c1a18541c483d50a2a146c28b867b0d1a0a0c29945c581f203cc211843b00da171406747058aa61c02381c11f043d1c0635c86b105261b2a2e2c0f9053606c413f82c88537013c3f041f181f203a404e8029004e01c403980f700160024006802303e208a415c82c1058a0b1c11d823f046a090c0798413086a10dc21c8423085210b421780bf0b8a0a6c06180910e021c0c14987730ee210543b747038efe1e0420a877c8e031d943b084150ec50a6e01385c50052009403880f700160024067824505361d7438482730e0203522e2c5530aae1e5214dc245004a009c038807301ee002c004800d00460a6c2e2870101aa1c4c38687050e0e1c3c1da8299041613644f08711093e14cc13281a08e03002c00680030b4a169c2bb85790bc2176415a870103be080c05481c50b37261c2cd47018ed20a643ad45c58b8a1c14138870102a6274c0cd45c584e61d943b3876307ea0ed41b1c0d7086616943218614853703dc1b185c504e603542d285a70aee15e42f085d9056a077c101877705361d4a2e2c70b00be1c0a1b1c75100be1d7a0f8c0f9013a02f44d883b1086e10f422183c507920f2c1df80f305220a8c15482ad056207c4062808f0b8a182c1b185530aae1f5a1b1c71507e20d8c3dc85c70f811c563dd85c70f85182e3e987b70f7e155c2e345c58f9e155c3e487cb0f9a10561f8836283e30a440f887790f0e1dac384826f0aae08b41bbc57d01a907c604d82bb052207c438b87190e3e1c7438d8553045a0514084871504da052415a81650bc209ee32185c483e30aec15b81f101aa16942d385a90aee15e42bd86150c1617240a2810904f60fec1bb83790f2e10540b38165090a052429a87ab09ae1eb220ac79b082a1e723cbc7cb0f9e10562ab838884f71e643e487a5029205920f8c2bb056e09bc13d82770fa21e5c084813f03e2273c2994363882a0d8a149c2930b8d18de16282b90782142c4f386568a17054c090819a8417155c0f085d70aee178431b82b50416142a2e5c35305e10ece2e5866086c70ecc1b1843306ee182630a86430c1127ae150865d05220a9c157865b0ce227a62a985c693cf017c4f2c66313c70d3417ac2d905e90ff613c83fc8b970fdc24585ca8c330b6401045fd8222217a247c28b022205121fec3fd091e172e0b3830f0b9618642fe49e1845613b415a862913bf177c323c6470c89277613a822f13b7136439b49d98d3e017c36949d789d213b437b45c784d608ac0de82b50b8e077a356c6ad00be1bc24eac69b00be1af24e9c01f05e91fee34c805f0d651946326805f0ca11cde0f082b50b8f175c32185e0872b155c1bc86090aee185431b8433072a142a0c6c1b103561cdc4db827103c2175c2ec85770af217842e382b5031a05923fcc7fb0ff20b224e8c43d05ed273e12c8213139b133c0ea49cb88e612623f0c095022220b23efc1b1050a04243f087df0591272607e89b108860b224e3c10902892716263844c9387042414281f081b303640ef49c188ca11324dfc28503620b22394c0fd01791a76239844c8bcb1b3402f869c8b571ca411f865c8afb16ac15a857d0bc926f6206853493771a340608788937307ac09b810e936f1ce40608656931f263c2cd49b58c4216fa4d9c45f0251030607e83c9018126c607e80c0935f0ca4487458f8b1e18f42f749ad88c6118401046018be218024c8c99106d126ae22e844c8fd7132c3f58833107a07a404d8095021e0f1411f80c0935301ac2d989a78c5e16421c6c48306110e261c683890865269622d844c9347150422d8506934311e4226499f8b2215ac2d981188c5711e4257453f8aa6106c29f46298aa614fa2f1c2b50c5218ac2f1499d8c0218fe317863e933705bc027497989961132462c4cb0a05220e0e681d50996133c46281e9110525ce4b98976886325e42dd40d98bae17642bb85790bc2169c15a843101b1167e310859e8bd718442f5499985fe25cc0a845c3807a06240a845758aea170a4cbc5c10ae3001c2b7c5710add16e62ba85b8932b16e416985750bd9264e31e858e930b261408e49918bce263e31e85fe8be318bc2f845b1840e07122b3c5670b622622302c6110c09263631086029317181430885d29313064408e49878c7a17324c2c5b10ace17340e24983840a06fc2e6863d0b62046a4c0c9630b99162631d858892ff18842e842fd85fa25f600385f112f718bc2b4497992c604624bbc04105f925d62fa82fe92e717042fac6110be925c617f82d312da17ba4b7c5c102a125b631e85e68b7b18bc2de496b889625a61d1837292cf04744b2c5bb12c718f42d84961864e0b4a4afc46309fd) (ReplayFast.packedGroup 6 0xa40128023069d0e2620f8444869f025c06482a1082d04fe09f8200828b0514070806d00160024006834f03620e221a7c34f0713013c418434f82120a141a7414581c203640618029004a01b4004800d00460e2421181ab07ea051221dc41d08890fd60d583f48847025c04e8417827e104e17a820087eb07b43f287e905910bd61a683c105e90e2602781b102120a143fc41f1883e0d3418081f085371584262426780160e2209fc05f00ba26da070c0d901860094038800b0012008c13380e1012a01b406580c9054a04fc1a682d9083e10ec19d413f827e154c356426781b2030c012806d00160024006826703560254064829b071309fc3fa87f30591099e04a806d0196032414d827f03620d3c13387dd0fb20b221a7c7f10fde0b22133c06d00a20b7c13f899b02fa099a16fc35305b2107c180833a84cf10041a980f70ca21fec13980d50b4e15e42ec82df0376099c1f6831e85bf077c117862b0abe1c1214ac2af05420a9c2e542018cc6016c351413f852203dc32887fb027e09cc06a83c70b4a18ac2bb822f0bc20ad20ffc2af05420a9c0ff41f18286066419f4165814e1af209fc2bf05760a4407b86510ff609cc06a85a50aee178415a822b045e27543158511043a050a07ec1ab04ee03542d185a50b5216042bb857b0c8a17842e48165028e066c0d0811f093e12b435c86e10aa618a410082b481bf196c02d869a81b3030c04e802900da002c004800d004603f405e89b1086e11041e283c907960efc06c80df0576026c0f880cb0192095c14f813f0a02211442a82090f8a1f0427387c6827f013c0288109060204fc00f833a83e3035c070c2a10191037e011809d13620f1422180fd017a030c013806d0012003404d89bf009e037c06482450012003441b81d70012000c09a81e9108a260c41f40df81fa02f44d883c5013627240f6883681b3027403680d901be0a9406440df93620f14221843701fa02f404d89bf009e032c06480df0a4212b42a640df81fa02f44d883c501360efc1e58443086e032c064852104fa152c2a684e508b612a40708503038e037a070c7eb01bf056413340d9813a26c41e483c5088603f405e806d01ae06ac15789c9013626fc0f6804f106d035e06b805f00ba1ce206bc74300b61e8a061c09d00520094013807100e603dc0058009001a008c07c81f101be08a415c80f30826108c214842d085e035c06180d90d1e1a1c342867b0aa60a5428d80e1046e08c4345867709ce09ac126c53b0283277c15a40e18d1e154c34284150d0619e427682930cee08f4049850110f1036621c82c7058a0ae407b8239046609042e586fd01b2048401081a303360b7c23e815b095e13140b8814081b303dc3fd89d50526179206bc09d01f20ae4079842f0852108c21a8413058e0b0407b80d90c961a3c34386850aa60fd406b85a30b4a16042bb860d0c2a0e241ea85150a2e14cc34640d9813a03e415c80f3085e10b4211822900da08e411982410dfa036411c82c50572033c285829a81b303dc35686510ff6275413982990afa036206fc1f1013a00a401280270046038415482ad01be19f433a805f0d0210b41a682d9068226cc01040df849a038415882ad05520a8c15f82bb056e0a440f880f900520094038807301ee002c004800d0046141421680c50e0e1b84365869f0d72172c36c85530a36105c06f834f088a122c36e84e9045a1bec29d86450b02177c15a826d13861a4a245c3c3077a1b5420a86d6869f105c2a9834f06961b6c36884a307e614f432285810bf20c3c24589c70d251c1e1a682d905e1141607080f1004a07c407082ad001a002c07b80710546179415489d505621ab42a982930ff600a44ec8023049a0afc07c809d001214141dd83c713ae176e28088550b8b036c43c45058d5a275403685130a0a18ac1d3835309d214621d3c501135a13fc26482dd074d146628c886110660424029451981b62152282c44501bf038c06f8830849b038415882a905460afc15b829103e203e4014802500e203dc005800903fe09342168504849b0ac415682a905460afc148870683ff193c37086cb0d72154c13780d50b4616942c085770bb6178415a81ff049a145428d85190db21b7c20185328a0b14141e0806d00160024011809705b21712282c34d088a01b400580090a0a033c1ff80968e0f03dc4ea89d90d5a1794328855304de03542d285770bc20ad4116862b0e0b0f1c289462b8dda017c35545cb8e0a1b822e2c8310b96014221dc3010875141606784010877014441840e183e203e404e8029004a009c038807301ee002c004800d004603cc21b84390876108c214842d085e171406180e1050e0b24282867d0d1e1a1c34286810cf6154c28d841500be1a0c33a8093035e1a24250887505de21ec22e862a8a0b0a1c16481ab05ee2762280c5010892141237dc1d51106133c28d85190a661bea070c0f701c219dc34786810cf6154c02f82930cea19e4093821f044a1c0e26581d281c31c1c07046918d221c0a070c0f701c206ac3fd85e5052627543488125043d1a460e984cb024a0892070c2c901c2037441845c5813a03e4079842f0852108c21d8435082607c4012802700e603dc00580090b8a1a44325868f0d0e1a142a983f501ae168c2d285810aee183430a838907aa145428d85170cf6)) (q (ReplayFast.packedGroup 6 0x9d436086f913ae0a5a13ac55f0ab6029c36482bd0d8908b635f80a70de507fe04987f4828306ac14380fb013a0b2415782a1054e144c37e827501ae1bc436686bd0dda13a411681ff0dca0edc10186e9080a1074222835306b21b8c37583f70866184c30a86170b0215dc2bc86450bf618e43148141061d09d614380fb03560b241508165069a05140684273814e1afc20a86c284d3016c04e813f01ae049635380a7024a037a133c4d707f208ae219860906f1078614380fb01ee01b40f081ab049a196c115844307760f1c16486670cda0abc27585da84572794126865b035608ac2a8855b0aba157c2b086710cde19b4335841b053208b427484a10c5219142c085df056a09e44e386548457093432d81ab050e03ec1648291055e0a84338865d0836099c289866d09d207fc33283b70456080c33484050875080e2a983f10a3610cc101853a83ff07fc1d3841d01a1099e14380fb03560b2415786710aa60a44126865b0cce13b4289866d0a020ed40ff8665082a19a4202822b088a0f8c28c85c5064108ae20d855306a60d64330866b07ee128421986290407191c30941ff812621e20f0c0f700da04fc4f1843708860eec1e383c10cce19b43328557082a19a410181250cda199c32d84eb03c207fa101c665050e03ec16489bf036e195433580c70cba0b7c13683b283ff031c15941e1869a0b7c16c85190a8e0d02092c2d9024a00820a2c0fb040502ae011800d0012002c0398071004a00a4061809501aa03dc05580eb01da017413381450762110c1dd83c7078209cc0b2824d035603ec0f086c10dee1bcc115855709ba0a4c10586cf04d207fa0f0c1ab01f6029c36286bf0aae08bc0f084dd082a0b241ca86c307ee07c435d41658dce09340b24145835609d40a2834d04de035c12680fb04ee1b0437b855705261b3c14082a10592156c28086f909d20a5a13bc0a70d8a078413b855b0d92140415ec4e7052f1fdc06d87ec84ef03ec16482af05421b2435b84e701b21b0c101c40507110786117855704d20a3c15a86c70bc213642bb85d703c105160d580fb049a1af4115827704061bb42ab82930d9a0a04164855d028a1bba13bc2af05421bc44f486cc84eb1acc06b82738d6a029c12686ae84df157c289426780b6027407b813f0d32278c1d883bb078e0f0435386ab0d4a155c11784dd082a0e5435483f705be1a820a2c27513b5050625e850c81b308bc2ab80d88157008c0068009001601cc03880250052030c04a80d501ee19640a28185035627ac126865b0156080c33640ab812a03ec061802500e203dc005800d000600042ab822f0526050432e806b05021644164856b0aba167433780ab04ea13641da820a849b06ac08f8142828308bc2ab80fb0526197414082c90ab615742b086710cde19ac14c84e904ea12840a0853e840703ec2af848f0591051632c809d01ee04fc4f183b107760f1c1e086670cda19942ab822f09ba10541ca866907ee0b7c33040d984d6146c12640d7869a0b5417740d581f6027407b80bd136203040478091076210f422083cb077e035402d80eb01ae06ac101818d01b20514115822f0f8906361538690828b03640a2818d0aae1f5405387c484070a0415089c8831b171c305826b0f8a137439b41458f7a029c3e540d98f66029c3dc40d781ee035c3d287a70f3e1eac26e822f0aae0e5420a83f70f521e8418080db0641035604e89b1077e0f2c07d80bd0122023c06087470e8a1cf43a584dd01ba08bc2ab818d082a27243a48291018e1d041358736812b030c0148025004e01c407b800b00120364114809501aa19f439587090476090c075875d028a1e1a06ac229047208fc12086b10cbe193c13386dc812b036416282b90452030c04e8025004e01c407b800b00120034011809501aa194c325805b01d6017433a868103be0ddc137827304ee19ec33b8673046208f40a986790342029c25686850776109416a83a70759077e1a682c7058a154c2ac868f0d1212b426140d5845203dc1e4823b046a090c06a80eb00ba278c3af878d028a1c2a06ac6ff0e4a1cd439382730aae03542d285a70aee15e42f085d9056a080c0ef409581b208a4061802500e2002c004800d047208cc11f8241012a0a5c418806d057a266c42f42bd858a0ae40cd813710bd0a5e07b80df057a016c14b86490cb2051433642bd8cae193434c86ab04cf03ac0a2c2730aae0dda070c05f00ba195a04ac0d9047e08e404a40d9818602740148025004e01cc07b800b0012008c06c80e10cfa1cac38489b101da0ec41e283cb0f061e1c1fd855706c5038606c80c3013a0094013806d0016002401180c10ca6016c02e86750d0203840a2883083ff0a8416441458046027406086530d020d340288145057a0afc15082a7019a19e420f8401014e11141dd8684828b013c0d48267019103f60d4818081c3027406082f5012d03660618029004a01c407b806d0016002400680d901c2197c327805b01d603b402e869f0da60fd40a287dd0fb620b43ec80fd056e07fa07ec1ab01fa0d3c164869302da09fc0cd811f0e010fd63278095028a0d3c15b82bf03fd0d3e07e87df0d2505160d5804f01920426150850a81c3030c036800b001203840a2834f021220c20f7c5e705a1042615b804f021207bc12b80c8869f051406c80c3013a) (ReplayFast.packedGroup 6 0xa462ee8594850326a408e42798c22164a13bc39705a509d60fd824503a909ce05980d084e315a4003426b8a1213ba134c1310235099e1f48308849b188431842438c421902120c2d312da16ea11fc25f03a908d61948164816302c4068422f85a612942f4822d8c5e1872115c97d05fd08a612f815c841711a41674203823a0806003856f0b6d07fe29c862f0c3a129a0f8c185130907be1cb81e185a6077e00385e70c7a15920dcc63d03dd068629c84a6831b17bc253817f8c7a186a0b2c995023905161c382d2828307ec08e413f92e6053a093c06b000e25ec2c84125894a0bec2fa8622821710842a7410992ca052a07ec35d037201da077c2f108820bca076c4090a65039e07d80e681d7054c07e40d981de0f5406c85ac81c3178c25f40df88ba12ba06ec0db012d03662bf860e81af18f431640d58b6a25fc0e040c3834e0d2425f40bf896e111c25a40bd89a20752055c4cf04c6075204ec03f05f502561b48091800e180c310856c811f001c019805d0ac501ce01885af00bb18ec2c1405b840a2612014c3d306cd009e0d889c6804b00a4012802700e201cc07b800b0012003401180c3012a023c11482c7012202ac329867d00b6017433a868103be027434180dd07620eec1e386850d16029c20a86790d0e08c433b84dd072a0fdc16f867e813b0d3416380fb013a102c1e08445084a0492055c091013a03dc11980ab017e03ac076805d017a1ae40b286d2817b090411982390452035406b80d9017a08b436086b50dee0edc26e820b04e21a5c06f826b02a61b3a06fc2410dee08cc36082c50572066c0d08137095a140437c84e9117d0366120823304720b1411486b30d7a1bb43728557076e1374149820b0d9a09c4084869481af0e1c053822d0d7a1abc36283b709ba0e542ab83f704e60b7c35d40d5848208cc11c82c7058a03ec04e840b0782036406f834d01ae111436086b50dee10ac2ab85010df20a4c27480d50d9d037e06f86e681b30f042058241046608e416382c501f602741c380a70d7a1abc362834d028a1114361842b0a021b2427380d90d6e035606a80db107a0b6409b8020817f09041198239058a08a407b865f0cb2196c3368557052616ac05f8665076e137410582710212195205fc2410cda027405f83b50cce037e16e814081ab04242fe40bf8816090433682330cb608e432c82c7058a0b0415c822901ee18dc0908655033609c4132820b09b214cc33740ab8466024407080df040202ac02d80a70d3e1a9c05ec3bb01ad02ae04880e1040208cc06f824104720b1c07b865f0cb219b42ab82930b5602ac33280bd0776199c20a80c70cd102f61a680d7028a199c20a8668815703842094091858e0b14160822901f6027407b823b047e08d412180ab01aa03b402e810b0eba1dac3c380a70aae1e1414983bf0ef202fc0488783076e13741058271017a1d32085c243046a08fc11d82c7045203ec04e83c9017e0244085834d028a049c06b87630f261e3c3c88557076e13741f8822a824f029c3b9875b0ede1dd41f883b709ba0e52085c2c5058208a43c6875f0eda1e2c2ab83b709ba0a4c105877b04e202f43a740d5848608d411f823b058a0b0411480fb013a1cac39287270e6a0f242ab80bf052602442d5872f076e137410582710e4202f60a980db021e05fa055c0ab0e56016c3aa40ab815603ec04e80f7079202fc04880bd00b61d4c05380d70eb102f61a681450e6a1cbc39980d70aae105439840ab8156016c02e875681571c8c02f872c811f0254061809d00520094013807100e603dc0058009001a008c055808f0ca619f402d80eb01da017433a8681017a03542a8855d0abe26ec34581ff04ce1a0a06ac09d01aa042c06e83bb024b1a140538679024e1862085c287069a03ec20583c1012611142128685014e19e415382c90352043442f40bd813a19dc05e85510aba157c4dd89dd0d1502f633b867d069a03ec04e80d5017a1a0c06e83b1086e0eec1e386850d16029c20a822f09ba19e43438395054e0fe41fb868d0cfe0a3c18082c906760cfc16b84ab032a113411284cb043d0376341834d028a035c34384150d0902f633e83c1017903561a685530ab21a3c34484ad035e130a05ec67d069a03ec2058445084a1a140538679054e02f416481a9021617f406d8836817b0a2c06e85fc811f03ec04e80f7017a26c4060808f01220ec422183cb077e1cac3ae87830f0e1e1402d84dd045e029c3aa83950ed60fe41538789051e0b240d480db021620ea055c09501f6030c04e8029004a01c403980f700160024006802301aa02ac32f805b01d603b402e869f0da606ac0928287027e0b2415386b902cb029c36b82e302830484010413f8aa215742af86df0dba1fd404982670da904960d580fb0d620a5409282c90aa215742af86df13ba1b72092c281051e1b7c2aa818d0e0102ae011800d0012002c0398071004a00a4061809501aa03ec04e80f700da02ac14381e101d603b402e81410762110c1dd83c7078204940d5816505920abc15082a70a0208b409f86c10df21b3c4eb82030dea07c428c413f855e0a9c28086fd0356029c13986c90d8a07c42738518824b016c04e8125027d050602e80ed01d603dc13481410aa215742af81ff049a035c37686ef0dca099e1db8266849b09342af855b0a02))) (q (q (ReplayFast.packedGroup 6 0xda21bec3e70a9a0df41844383879e172a1c0c25f03a50dfe1c1843d07010c5e18b82c085070f9c2a685a7062e0a0a0c9c3c106fd03064d880c102d70efc17340f782d6064c0ac40e181ee03822c5c03f0b15149e01e8526810f01ec043452185421482024c0390091128603c84a0875f08cc1d7413f808204fa273c47909cd055e23b81568b9713441b9455582e215521b5c41d06d5153623f854c8b93131c4d1428b84be0342026c28b00990f0e1e1823c8b2f0ac42cb45878562161a2e3c48302b9171626881d28b5f0f3c1c383728b5b05c408845ab872e0b421a4c40305bd069e0be810c81c3069c1a480e082af05c40ab45a988b6145a29cc4c907420dca278c53909e1169e23a8319060d169603f857089e713cc22645a384620892127c24f03a5105601e84148ae7063c252404d809a15ca11ec23d04dd168604180948b3700fc19582ff0b3617bc012899300d1156e19581910ab5167e26384730a59149e29381508b3b0c1c1a583088b370cac115455384be07a40e681d3089608a40ad810f03520a9c0b685528b33097c2ab4597885e0bc22cac26707d2112c1b9457983a608c40ea455588ee15e2141c47f0505153e14f81110aaa043a1bec34b099a0df426684a30a9e0dc22c9c47b061116461b3899d0a390b3e228880081ff17ac16740fb81fe03ec027458f88b60ad20e2c419038916360be811081cf032420280e68b170ca40f043af8462043a1d5c3af086e0eaa2c3c42f01e505e60bd817703ed05d60ba817903ed13ee155842709f60c02076c28901d9161623189c48b070d6c03b458186a2107c1a0457f863205f4029457d85560bca2bdc35313a20c8a2bbc16f02b2056c2228520895f120c153829f02b90a6e15582f0835f12bc25c81af0535126e0b8849a8a4305bc29085690aee044224fc3d3093d15e60ad8159021a04442b6827d0af115de13e85768af30a842bbc1ab03ed15ce20780e68adf102c073456d822208e4086456b827a043a2b4c16f0a4208e40884565821a0a1408744ff89fe141c1de826e8ac702ec019456186560bfa2afc24d0c3d155611985548abb10a4079455b85fe163c03545578906056a2aac1b104fe07da2a9c23303ed154601e834c892f13441b7440d892e1264144840d05bd0eb61aa833c815f02bc16983ad0bd9153e1dc8425884a0b022a6c3e7060d152e26781d28a93081403f85138402046a1b5c3b906d60ea2273c4c7134911160ac82a102b50df6200840706e106ce02a8051036601da072c43d01ca0df404d8097047626c2164c51309cd094e28982528583144c22241f78a260b220fac1f7058207d22a3c3cf064a0c220a5c413029514fe095810e82c7058c28640a98942167c054453d87d6032a29dc48104ca056a29ac07f040a07021e5c481079514ce06d80548a6300f4034452987d20c1a293c48900d514860b7810c8a37081c0b241398272043228cc0411331130e09584c28a2f11c42264513900611443ff417388ee05cc0ac451192ea17021e5c26502b90de601b83ca861f0de4187450f88ea0c64182450d807205320c0c28b03010f061e083b905cd142e26683eb06e114260ef82ce8a0b0c9c17d412583160c9c0924501821a043c0af81d7044d13b6195818f0249137604184dc829f265c0a744eb87d6128a274c07700a5104e0af841289cf0a140d482c889cb1154227893689bb081c0e044d988aa113c4a844d786aa0a6a12ec4cf03ce0972262c07b10dd130e0eb810e897f09342da44bd8466043a25bc38f05a112d603e83f8891b1154227895c872708e40a142bf87260afa024c16300910afe10482be824b01040928487091a12940a685750c4910664bf82948823203c005885e857f01e4208410b8a561494155810a850714b429182830641089e0a782bf0385088e11382b90445036620c80d8895b0df41b843f180f20fc2255c3cf070e128e26683728943002c14a449f85fe18041b3448f801a2082245c2450111122613c85c088df02441b2412580820492234c44f116d049617d81250bee12242ba814c888714a422585268877063c0a6443983120472219c9670299108e00688108837076c0e0441789de11bc08d441583120532209c12b0219104605d800b015a167c14a43fb8ae2174c0e043f980160d3212ec25103a5094e129825c87ef0d5c03b425d84ba0b220f6c1ed02210a3e208828f01cd0fd615480f287e3002c2b843d5889e115c45b43cb80de0024138836300910eee267826303a50ede0af81d7022106e60dc83428113036c06740878112021c1dac1c10b3602b21d9c30d05f503d619482d281b303d406c434d8bba0d321d8c5dd0ba90eb62ee85a0874f18442cc43958c2216321c4c6110b0d0de632185fa86ef18842cb43638c5e162a1acc63d0b090d3e30a8432800f158c003434d8ae6001a1a1c565000d042e2ad810a81db157407640eb84fe03aa061c559018503e62ae89bc80ef03fc03b40f381f203ca19ec56109850c862ae85348603156c2a742f58abe143a179c55b0a990bc62ad854a85df156c2a442df8aba14ca16cc55d0a6103f607f80fc85af071415f814e85ab114c22b895a858f07140a882bf936a17420d2c34308720cf20cfc19f0576069215ec08306c90ad6264844c85331334226429788ee05cc0ad42958ada001a149c06f00d1) (ReplayFast.packedGroup 6 0x1a3a2abc081068512c622d84b082a300f40a841c783a6071c0ea450d885210b42ca419b8356066c15c8142895f062c28641c78462171c2ab84af0591042e0e381c902150a76041807f1121036614e80d88d67057c34146b18196028406746af81b6022405080ca8d5b0d6c17344ad87b212b218bc317012d0efe1df80968cbb036c32e45358b9614d432d468583a615e41644583835a160a33cc1b7046607da258c54108f212c2329c2590a5a0aac0ea441f883e0cfa270c2af05e10fbe10383fa854710841f742a1922e092c47040a1854603ca04fc2a1013e1a140538678813f027c050877085431cc432980a30e4d09f613e82a103ed090e041897f131a090c0e1836709c21472219c04108651a4619681910d2104be09788108d572054354c8fb05da23d233ec8cf08a6229a199c33305810b0e16182c503e519de1f580ab0cee0eea337c32b0cde0bfa306c4c708f21832167c2cf0cf914d61678534884b0b3c2124449859e1122184c2cf06110c6e167831a8c630b3c31843db859e0f6a1bec2cf06f90c4e16783128aa70b3c2a94175859e05d20bcc2cf02f1155616785548a9f0b3c2a74521859e1482164c2cf0591094e167825285830b3c16041f7859e07da284c03f06521422250c46109f90dde1d084ea869f17d4282430f861e0d3a045c4a106ee022a0a0c14103a91a9e26585a88d4b11d422646a388f60c12350c57112dd1a7e23889aa84ef0c9413b4293852609c234dc32504cd0ece01d83b28d0f1a1c018469980e6046a34bc20102311a562f785f712c615d421c85c30d2707ec12280bc8d031a042e14691933e01a220cc41903851a3e1d083fe8d1b131c34e468b8656063c0d0468988be145a343c359068504fe185813e8d071054340c96508710b3e16787fc8a2314440a642d3865a0b4a33fc189023117ee03f85fa8ce300042194669899607422f0c13703c6043a204c4d1054619a21ebc4630bc10b6616c832107ae102432d43bd802e007c077423d8996257c33883bd04791536265854c8cfb0ee420482c085bf0a2416f454b84a2152a33dc16f02a918b60b48603827604320d8c6030c5906060d881808cef071c32d8093019d105e0c58118841f11c4260840c81af035c4b1896d071e081c20b84b683cb083c0f281d08bb3020c00483e08baf175c2ec4675870a196e26883708a6b14d432d449b88ee126a339c48302b119c6265821908c6141a2d1c0bd0b461712337c5ef02ff05fc0d0466d919a234c1ba88628cd70324334c2a903a9199e0b681e70221060e26881d082bb060c23b815c8ccb132c26782ee8cc3097c0aa465f838217344b685aa8cbb01441a881b288931124223830706e20dcc203865b8772109232cc2ed0a11195e25c82a7043d19564758191118d183e01b863c8a9306240c888dc8527269c149453f83ae14fc2a445e78b3a103c19145e581b60fda019c00b0065156601f860e81c31564070455b807e156a2b1c00b0ac50df623f837c8507133414143c980f6179a198c47b06610c262f283e3061105ae1e4816a8ca30cdc2d8464f81b60322035c06b079e1936122864a8bcb0c241ee85e48c9703a4068464987da0222323c1710c030444300810c80b7062402d4641840a1902322c207087117f605c80b68bc711fc2f145b188fe17f21b2c1710a75052e1c7814b06ca17fc3038963076216c426e45df831604222d8c1d7037a043c095811a82970e3c2ef85b0821304240eb81c30b9a173c4b185bd02960462084c10f022204ac0af81090231190e0da80768c6311d431846418b1a069c300c1d702561802158c2b1060118f610089888c7700dc2a44639840e262231bc1710219071610281c4850b0a140f94151831e0542318c32f066a0b0418a83dd060d18be02082fe8c33092c01e86188c5b16dc08d462b884e0bca14cc47905310f8601e83e08c53130c26e457788fe271207dc0fb0aed18960c5814d08260462310c4cf1341187e106811a8aef11f42bb461d854a0c0230dc57701f705bc07d43db88fe0f6a101c205040518664cb85c28bf708141fd41f182e607c414b45e783ba070218dc31b0bcd06fe4bf81be8bc70fb418343e18ae217ea146c28d0a490f6e18483e107b617920f8c24503e10c2618485e3060d185e0cd84b28c2b08144c4403385da02ec09880328c2704c408c461186ea0d9a11bc23704dd183e194897085a3092c0a841df83be0b420a2c325028918362a0852c8c17003c432460990ae003c43d4603806e15c2300c0d50235019e4c98066815f0e5c10480ae8bfb0fb418445fb8b821052117c18f065a08ba2fcc39113220b4207cc0f90a55004e0068013100d140e10c850285a30e4416845e7863a0b022f2c31305820cbc18245e3866a0c4a1fbc04f07ee015218bc23b077e26c2142c287050a0c5c1618287050a01dc027438587720e122f0c2190251086e10d80aa8bbf262c1b24075863601d4029431780aa0d5c027431386260c5a212c3090b3a10922eec435086e0e122edc43f08820e122ecc7b50e76028435745d78bae1cfc04f86b48baf029c051865887ff0dbc1ff83728bab0ab407945d1835a01da1ffc3ff070915f60af82450aad02b64c780ac8a9b08640e845478afa140a29ac3ff080e0c1a25fc1db0a6909ae106811b097e09aa198c33106260c1221ec2d30a8e)) (q (ReplayFast.packedGroup 6 0x125417b405980ae0cdc2c983dd08f60c14025888b00b20c8c2aa835c80b30cdc2c9847b060a015c41a80191016002401b804b11160f3c023845d06aa0d4c17b82e7038e0e1c2d0888c80af012c19b850f00ae225444580fb08ae221202bc45d066e11ec18483c102d60374198850f008e164c1f183050032007c0d782f10b0e0e7417382e90a1e02042c983cf06c2015c1b3866d0a1e02042c983cf013e184402c8937089e207a02cc081001602ec30889370262158c047838900b216dc309405980c2018c33140578bfe181c1ac80c1013e002c05d83f9005e016402b86628097011c19b845d08f6012c287801f0b26006418483c102d6037404c80c5053d045e19985f90266233a062c09f0016030640f844f1039027e438844f10e50266025845d066e11ec18483c102d6037400c801f008e202c444885b075201f4005840480970cdc0258592812f01f4040885a80970f3c0a3804706c20cdc22e847b07c60f7400f8305003203040c982c5012e031c062845d066e011c1b0819308f6051c00c80c1012e034c04c8651072a0b742bd844d013e012c013820f0725027e11881610392195a025c54b013e012c41f880502622132025c54b0616045c02584950965012e040804b013d058627a829a809700e40958211021a001c199858902c2012a08bc039028e066c108854b0102155c00389630b12012c0af8161022e04341994117830a027c0fd8231054e045c112821f04fa229a108c61d001207a4413821110290ea6444880b0262224a1cac45d066e011c1b0819308f6051c00c80c101320b9c1ca82c107520d5427980de872b0e1c02383610ca2006422e847b073a113426981e90c3a00f404a808106bb224c2298884858b0f3c0ca82c5053f02041e78361007a15442b886070b6e0d9c336835d0c22201c14f887086bb24dc14f8822858b20d442d889900fa19042e840c188ba05ac4d882c105720b141aa86168137026c060809685e3194419b845d08f60bdc1aa82f085ef194419b845d08f612cc06f842109c1011e332804704d300744484047866e1174334850f0cca194c188884b124e011c00f82e7119a0064174881b05ee00240378131078e1a640fd820d040a24bc46288f8808f19a432983370622011c2578592808f19a43328653066e143c4258037124e0c2c1ce801f125e233400c820d103609a4004806f026216dc1c48395005a011c05d80d306ba21ba334c6650ca90bc617881ae8ccb11ec19b826689af13944a142f189c20bc425982bb09ad1956246892880b7092c03f805a8ca70cdc3514641931a1842135c86310b6201c438887910ee04c4135462b9266114449f461d8c3a0044004880e8c3b20dc00688048bf304b4199423b91b2062446440c184760302210c3370842164a14fc1890c250576153829f05760adc0ae81548b8704d409b81f684230434087815f03ae08422b7c44f109d152e44984511131110e049856e887300fc2b842d9899e0754295844308f213ea144c2d90512152a13ac5c304ea10e2120c32d048205422eac00b08df01f41c7837508dd165e103824b0d0114c61f680d0880b00f40c48696827f013c028815f027d0a8e195818f0a3103262cb80c901a210141514489891214c22e8c037001e0a521dcc20507710b4602082d08b7719540c4818f11a10c5e18b809a86730af44c5823883a7074c2a78668840701fc101423387d60ce20a1c2330285047e118811e80cf0024033418d865606322d4c03f0cdd08f610c823c83bf02040ef4565810217e2091c2b90245157626786528877095c335423981060702013c239004d10be01e843a856310bc15840f788fa03da0a5c0830295111603f8640838b01fc0e243bf808208aa039c07302310ee610488d485fb0c3401d83d305f906b60cf81ad088a068a1aec3b9077d073e1ae81ce8a2301042884521840e226a281c96d01e9109e213861c895f100420e82c0893311841d082e688e3097c114868502b50c5e18b836e856b118424182b482ff05440c7817f0b750dce2648372852f069c01a857e82e70a5c2908172838f132c12f81c68863097c0e64415831210c420a408b801602ec03c808a865f036c027430387d214a4181844b066a0cbc1b883730d620ee420582c0885b105c4b284ae8853081c08d4351899216a219cc26507960344156855c8667203c45b8131114d0c6615481f6825f203c097881c85e710b42ea40a188520282177c33906650b2620382c0855f0d64016427f86a2174213ec1e90e0509460e881d3048a07ec340422183d2074c2a781d08423000c000824b044d03f62318137042204a203bc0fd00ee073e1ab8498833b11c418c817d0afe03f424c4195832a201c0048830832b003c00588048287089409a81f682470aec1098142823f088415b81f281d703ac08f82af0bc206540fb827f04fa0442075c0eb033a048c086419d855e19942f0819d05e618ac177843704de140a0cec11f055e067407581ce823f0abc2f0811f0cca03ac0e981e703ee073e0d5810c82eb239c22788e8823f0abc2f0819503ee079c0ba811f039905d62f0819503ee079c08740eb855e17840d481f702f205d407582c90cca073c08f8564833b094413081f70bc20672347c1e3059106360c6856083df01e40f74561807e1582033c03700de019c1a145c78992) (ReplayFast.packedGroup 6 0x7444d42e7831a0fe4173807f12050b9e21c85b7128e185448141c7838e05fc1bc8406838f0fe4106818d02fe0b740e3807f0591071e01f82cb087218f42db83ef06ba113c485418d86b205fe17c818d038e028c1fc82dd031a06bc0e3801d069a1344183889b113a225c0bf82e711150c1e268803f063e251c1838879061a18f419c88ee863f13441aa807910ea0b9c18f4355841a00fc21c863d0b6e09d430f83f511d50d36203803f013e01e421c834d06aa188c1ff85f7041a0cac0c8841a86ab00fc31e83fe867f224c03c887083a70e8424b84d112f206bc0e985db02c60f0c19f84a0838f0b740c683f9038e117400e81af09a2145c2038079013d0c1e44d807910f1071e268843904ea11742688517038a05d20c6c41306aa071c23084c907420fe421381910a720f3c2b0818d0bde14dc4b183070a0d109e00e8896838f00740e3442189ca18aa20dc4a5013a121c4a041c786aa2234209835507f2225c44d81c71139104e22e841b0992145c1aa841288370d5420d841f803a223220dc35505ba0fe4209801d113a226c2cb85551115104e00e84068817252c22a894087df0fbc2618428880f226422a8894880b046c08e812b0c6e15221ffc94508aa24f21f0c3e107b3104c2024181821e0604088435585ba0fe41aa83d592020f0622888fa876723b41b5c45111cd0d5601f83538a7e17ea051c3a10a7211841ef80a309a20d5218fc87b02fe2192186c07902810b9e23b83d881370e7c35780db00320b8c1b5809a838f0cac0c881c70c710b761ca82dc814b15842ad85ef014a159a162c2c5115d025604a831f06a60d2c173430587aa0c1445c428b834e16340f385c281cf097c2a9828b0cce039a137c45110ed05ae13783a1092e14e423084d106aa0dec0b5426f88c218820f2c47309a20fac2758263015613ec29640a3892e13440f2837b04de151c051416389a2125c1e083fe80bf097c02f85a30812193a02fc55300bd05761d7822480bf134412f823f02ba168a024c3b3061a058c02f8048867f10ac254833e88071144411440188a225321fcc01f07050fd609586368707233c22888d285b305c42d68637072611dc0db840c851313ac1f5826305120b620bfc17f031e0e1c1c185a8815b10d405640858102021207cc03701f1074e26581d2808f0d8402340dd88ee03721f3c4830a69067614b819c87c70a1c22141e5899607920e2c45d03890f6611f8471054e08a219cc1fb047d05fe19583390d2605fa056c3d9015a196a19cc4f10abe1a2a160c8bb117e063c2d442bd865624d2071c2c107b20db4056c40b0d61021e21a80e307b21ac2042c08706720af404280ac87bb114442943db86ea24821d4c82b075205021e3c88107e222921d4c80900f220320b2c327031605920a0c20102810e8e29184270a550e760fd8238851b0e3c1c8889a820b062410381050ce102ce006801910250286263828c8113036c1f584eb0a7a022405980a0846709941f5823309d50e562298459126d0de61d184ea86cf039c068431588a2237a146c461089909ce23c84c70a820a3418a423384e608ca0fcc4eb07d60eec05582630cee0b6411881f90a5e0a221aec90706b2242204ec32b013909f6103827d08510d6622e829886ab0e8429c85c706de110420f83c0866f24442288914866711444ac4331843e09d2190c01910290c562a084c708f21834188c52508060c82184c90d00322062183c1fb13110c1622c893e80e704c403943018012196207cc00900de0bb40988686815f01fc0574047899a011c14f80f8824f00f40c486a10c9a049a17bc3ed0b6211fc17b83008607006430e4237846e222c4758841040a183a180c4cf04c60c04215852c860302ac13183f501a1049e01e8189024d0bde1f680ab04c602c206fc03d01bd0bc623488b885d318142f5838f087905060c581410d410b7645b8451117909d62db85c104e90b2647e844f11f50b1622988fa856f114c44942af899e085c12c81d4816f03a405b41ad88ae23a208cc45b023105660d68158853f11842bb429b88a6115c499428389b2244a07cc3e708fe0f6c14185a7060e10dc18082b7054a03e213ec981083508de0088840843f17d431742118316080a107c3d3045507fe1c383cf06e507261938961095618ba0e2c47d0899051610483fa8233258c4b6854108f2046c08c81fb030a17240a284b88123071407a4029808202440144141848a05020e3c1ff0b6507161e783870b9506be0f481828337082403f865e8307060c2a785c4832701f4308416b92f2147c051416186960b22099c453123504be1948518822f081c10288a281bf063c35040dd82e2056a062c08309be138c2c840a389fa08dc283409987d214a44b58302812b1004203836c811f023c23a86310609023e23a8315062212bc212406382460892030c3910ab101662dc857504e9015e1f484488097007419b845d08f6164c18283dd00ae012c191835506a6037c17b84f305cd012e02380590102015c02583370b260f3c00c801f00c2231c40988e710820024098806f006e06c42ab809501460aba030c05900ae007c2aa80610cfa007c00c80630c3a023c41b863b115d023e0238081066e11ec182830b0032023c229884d11f60de401b857d0389023e229881c80c7045c0974061866e11ec18281c70b32)))) (q (q (q (ReplayFast.packedGroup 6 0x1144496409588a2246a047c56f1099022603f82c308650136044893480270c5446d400d803a0034026801307d2023c2e5404d803a0134006c013090600341f4809904ce167430d83350d62103c2aa8322809b0074009800d07d20264047859506da0cd40b086b106f601342b68111050e07ca047c01301320fa40068399073e023c18986b1081e1094225837107c6060202bc189007a03dc10140138026016a023c6470023246c227891c801b011c0088057001a025426883e90132196c1f385cb01960e641cf831307c60944455409589a2102428683e912d203ca008c057114e0034023805709a20044178406d87d214d202bc047001a134414d847500ae113202dc91b08a22482023c013012a22d2006c00d0026011c02588b4808f004c006804b0265004623a89c0801b0b1400f8011008e003445d88c1114e016c00e888480b7064430a805b0b6622ac1168483056a22fc34d81a0801b007c008800d11a20fa429c801d0032251c44b882100fe04b413e8944801b007415b806d00220fa429c800d003e0074111809900fe01540518483071a1674171833501c60db435883c506f607d4026867305e6175c0ed81d910ed028e03f88c7046e169c0d6400d8032003408280d5104901b600f804711ae01b400e889c80db18542da897f097e253202fc01d1115004600f801300be004404a88c3116220e445480370322080c0364095802604ca02fc01300be22d2036c01d110d017e00988f700be004c00e888e80bf007c02380130596017c03f89251196186410288e303e20b5202fc00d0611015612580de808f0df400980470022007c119801300be0de402a405f872a230c4588839115222b401c82108023212400888b480ab0e5444340478026011c1ca88b480a309bc438401380da004c02a8051035e00640ca405180260c0c03640138032015403682f900a2004c02f845d03a601b400c80510026017c04a80fb02e50256036801900a2015417c801d00be007c0ac845d09a2145c0c480a30b96125c04a8163079e176c0d98325018e14442d1815f057613a2051c38704d6002c083409b88a2207202fc05505f2028c036801900a20154009801d09a2007c02f816f070208fc33081e3054e089202fc06d0032014400f815900aa00742688173010e017c2e583cf0d2a0cc42b082bd011311444a2405f82e60e1c1c2865b079e0564135869500161584410405180aa01440d7805e80a30064028405f80be015426881c500da015400c805f003e117400e80e509a2079406d808908760c5c2e585a306f60f3c1ef824505de038c356813e80bf017c0d7805480bf0064028806d00aa006400f801d09a207e402f80db0876168c12280890b960f3c0f282c70546123c1604089803a0b9404d405580aa0ddc00c808884f321340078870831b21540078878821324e4228894a8207062408440f7840e03da044c06d01120b6c00e801f04f20ee40ac8279032a004c07b818c81130154036808902060024083427f88a2213207bc00301670b0c341405580320b3c059806d01ee09fc16d806d003a09e402a801f02e6016c0ac42db902a002c433427f904e002c43d42799016002c42d41739026002c43240558a7201b40ca83a108c20be40b9816f012a015402980c702aa160c13f849882b32044005886281ef02cc00f82cf003a01b4028817f038e09e40ac80f685af155421042cf80da0b3c009c01308210b3e036861d00a202ca163c8c1001a209a028c4c907420dbc1bd8539003a0be406d83df01c60b1c32e805106b61262163c4c907420dbc1bd846106360252161c15f0c010a260c4824b02110a064098009108109e64088009107d02ce00e80b283cb204c00688aa816702cc2a5417f906a002440540b381660f5207bc81500122112059c01901ee02cc036817f038e111426b41c7904e002442b417f81ee02cc036805b02fe06362228205000602740ba417f81ee02cc036815980b605620b5c825001221520acc205000618040ac80c102e2204a0acc00910a6210422a8555109d03de07b8147880224ea07bc019016603dc00f88d481ef082407b801f1021041e201881c81ef01b4004800b01ee040c0bf806d0006000417c8107028e092c16382d70b76057c232816a820f036c00f88c702de266c0b5844702b103de036800b020e03dc0bfc01f10c503de22e806d0006000417c80f704960b5c0af816b813614cc197809506ae190c0d340f7803e231c06d80f702de0fda083c06d0012040e1ee884c816701b4059816b1109035600182070206041c06a842882d7003400c880a820b007c0b540b380da05fc05988af001a0c82059c18d0166230402d88aa816702cc02d8105129d06361028003060607c4182417f803e01b4453816b8032108a051c16b014503661618392814b16dc2e08624813b05bc300406d82fe0ddc036818d02fe0794036828902fd01b6173806d083e01b41fc818d02fe14541b080a5040e00fc19581910c720a042db85b30bea08b404e8561094e0fcc06c40a586f2225a036c3f9041a06340bf81c708e60b74266869d007e0c1c18f88ff099a00fc1958191014a26241e785b70b66128c1b883a304f217d4116839f05c20b6c1678069013a1294036830b09760d7a18fc4390b6e1012183c20d022601fc10186470b75071e0e382e785ce) (ReplayFast.packedGroup 6 0x65401b85710ba601cc471886511da238442081dd0792162c2fd8007111501ce02180b307c1019602180508027040c0098073008600b603f807b01062194437887b01be216a009c103005a004c0218064805b00b408180738006044c0398844805b040c021807b10da20c4435887b031200b403783290911040e1ea83b30086065430c81468063010c0068031010601ec00e885c81ff23ac30a805e81f3010c0ca83e0819b14b415880cc81ef002c004882e81bf0fa4096859710f101ce11d806f11f61aa403940b380ca01fc03d808310d6216c43783eb06fa13ac096886d070e037c43c40a181f2238204ac24b008f011c20c406580f62192023c3b7029d010e02181af05ae0f5402383b300ca028404a81088143165c0a34095884200f40c480470086003408984c906a212b40cf804d05be02942f585f5066e0134264800d065a0b4c1c3837306de0f3c1f483c30ac206943d7892109aa1ec2021c2d70085019e0b4810d03560552022c33d075a10fc16f849a8087025404c83d50766020c0218047008a0814059404585122272021c015008e0ecc0418043008a1154033801d01ae0a244a140678106040c1258857038e0454413404585122532021c05b0766011405084210b1a075c0f48099008604041ea83d30082020c12581c3044e174c2e785f50b7a18fc033862f05a214741a2818707f902860238146808b011404ac3b303d20192022c047008a2534480892d11da092c0418102808b0f0413f83b3014200e40418095008a011c062c451127501161e9824b018a090c11385f3052a011403340e38082029419380fe80af0d3c0524047808e0df402381af00ad02de228891080af011c11980b700ae0ecc1ea804709ce13ac1c3805b0212037e10381890469015e02b80b7808e028e006833680af0ecc02384cd001a044c27583eb070e015c239869d08ce013427b852d048a0902044c041014a17ac2fa81c880af0ecc02384eb008e015c08985bb070e0044044816506520e9422a851b12810276471832711d5011e02380b707a9015e05b82c8808f011c02b848d0aaa24a202bc09d0146011c472892f00ae09a2050c451124d027602380a301b61952023c2d70146011c0418153013a028406f817d088a148430040df814206840ba40a18032036c2738089022616ec40988eb1116166c10283cf0916261204ec03f0032020c06f80a1013a0d4c0ce40df8032036c27381130b7600fc04482810406222a050c03f050203540b5409d82962102023c153014215540418407040a027402380a10aaa04c2050c0470146054c05081130096020c2dd829f01be08140418985048a192206fc1e10361028602380a302a60064025847f010602840c540478146054c06f808301c6045c02340e38226036c1e5853b023206a40b680f70345037e051801902a6223c471881901c6002406f41e1807a222a0d8c88b033b035444d418b831600de01e80371081062e08985bb0316081c300811d02be16dc2d985710b7a0534140418b913605ac4778211128d054e00e80a282970a044778207019504c613281908233054c13940a385ae028a07bc4c70902096c2a281b081c3002440b40a381460cda06bc19d0a1e15fc2c085a68147038407b81d702120264103838f0296028c26e86350b9a13bc06b84db126d03de087812b021210a42db85b50bd625fc12680f70133026449340f7840e0e3c0a584b709ba13bc271846b126d03861d9842103c207ac263847301c204ac086817702f2151407b813108a211b4411892d04a614b41e78565002a226207bc54502be131c23982530a4a14b424983cf07da246c07b893508b612c415384fe81ef062c193851081c307ac0eb84c701c2114449680f70232251207bc4170b6e16cc2f5822d01ee0cb410540e183d6075c263892701c224d408cc45b0a82046427f85cd0739038604181d7090a105c2ef85b30b6a091c124822d12fe08e40fe803d01ee038434841e18766108408781110b1a04ac0af81e108a2214c21684e712890786426842d09ce24d20edc28d06d103e6473884101f2204a0ecc03d012106c6188852c834300f406a840a8113101c0c4808882cb2514276893e822b0f642ec40b9808200e442c40b7899e0882056c33312a9024601f81b080cf0f4c4bb40658222043c0af812b0829017600481a0806302040b2402f896a181c0c9402d83120b42003c38703f6001c02e8271134e01bc01682cd006200bc08a80b9016e0192016c1fb006e0024003805d00de0244033811501d217f401640598652134402c4093815a172c32d86b101260e120e9c00d11c1071647c807d10cd06ce01e803f11c506c601b8842835b00fc194820e81cb0e4407241a1806e01bc343419188fe0fb42f185e7019d060622f829882df0fc441440bb87b621b2054c079017602a20b2c07f00f221a20b1c00d116504fe0f081ff045503ee193813f0b5e08aa048c03701f5016602c83310bda0242035c9a700d5058610f85b682b30c2c4e5413f865a0782099c3cf025b0e941b9406b8b7a17c40354105872e08340b240fb80120a4a07bc32d0ae503ce007846e81cb0bb40dc406b80821584195818f00d60542071c3530072037e00884451091036e230868c8113081404440d58c8a03dc10040cb8362130c1fd40a3876216e431484288133)) (q (ReplayFast.packedGroup 6 0x640084015801e108423980050112133c04280790aba0f9413180ab05561494153869f003a004e0078421000a01142678089010a01e40168043022600ea003c00f0842001405581fb002a001c00981a70256046c02c85b2802700540028007001e108404484cf010a01e4239855d079e02e402680a50bea004a003c00f084211cc04484cf010a01e42ae83e504c602ac1558525054e1a7c003801d834e05f403a833b017e124401a8052800f108400784cf0d3e0054044808500f200b402280430172001c48c886f121e24bc44889af03dd001600283b28023046c2db8605005221d4436886b10f2041442d400580ca108400881a7001e02ac019858d03ce075c0be84cf02260e4c09181b7036a272c027830b01a600140a1801d00cd001600780ab03f6098c0958421099e010c10d811b0b6e0e9c0318001000a010405d808d10d9018e2fa807312ee0f3c2cf84f90d3900ce21080110b1a078c0d38065001e044c055803300d60074031406b801e1084267811300cf119c34e4059925601ac48c4033801e02ac0fd80150086108400881a70256036c10d811b0b6e0e2440d892710de243c0198890802724ac2b0891880230ecc032801103b2010c0ca800f099e010c03380928023003c05581fb04c60eec267808500ca108423980150086004408580ad03121a0c147811d02be03342db810d079e17d4091867902b225da008c0150172003c267805901560214021819500ca108406d8217043605e449583a90022029408680130cf20562032c3b300ca10840d3812b0b1a078c0eb817d001e010c0898393057613040da81ab13960c2c04384b1022602ac131804f03f60894069811b0b6e0e9c2fa808f017600bc436807d011900be0178818811f25dc1e780b0810f1084007817d034e044c2c683930982272c185812b099e1a7c00a80ab03f6046c2db85f5015a01044d782fa80cb021c0ec8043001e108405581fb099e01640ca8065005a05e4086812b0a26019e03e805080cb003c21086a7015607ec089815d02461acc086405983c60ebc0e840458112097415780788077097405583bb04c60d9c0f182a9044900be005886c805b096410a89cc8043151427f4013808217d40338505078d0046479887f12ae228405c830c801f003c008801308ee05c431680890222079c2068079008a09540cb815680270044007811305b1004600780130022003c316825f01ce199c010844b0452056c156868f0ad607da008c00f00260044333848301ce16641148169055a07dc34784bd0861004602c8043032a004404f808f09ae030401d807d07a600bc048402184be08fc2bc83188027186c225802c801f0ecc032800f0042004c00c808700fa012c036c57f034e05f423a81cf0c85012e03680c08043003c010801380ca021c03e804307c2012c009409382820132014c07d0326076c48a400f8766016c007808700ca01f41f080290016006441140298052002c22880191039024617e893e8053051c1ba807d0051003e043800f00b601940488915129a0f4c21081a702560ca40b0867e812302dc062837500fa0104194849e801f021c0488043007a2434424886d124203cc007807d124615c426582748123010c028804300fa024448a8013035a2532048c04300fa0dd40258451005224ea044c1e30ad5021e00a809880db002c1f0406790fa05bc44f40598caa00562688015010a016412f80e70af2102403381f680b3028c036808711da021c02c8920810f021c036c06d08ea1082043c3b308a2016448d408583ce093a03cc1f702f2180a025c45104f100562688015005b097c3338569047e19ec03382a703ed00561d98015001a008606b8420802b010c0108015010e012c1e78421034e16340be812b027604f401a81e703ee014c12b830b00590086021802101560eec28583eb09d602d42ee809280e7223c43683f11031015e0058816809719d42e54031913201e443b4021801a010c089818303ce10840d3817d02560e4c0db81b50062196c24b8349083a127418d839b004100c6076849d009e0c2c18e83850b960f3c063802d817a07ec08d85b70bea25dc02d400380060f52009c853001e21da003c86f001e212a001c0030086001c3058840800f001c00a8003008600dc4328841111601ec10280ca8007001c00c802d0086000c05980310096214442683e10002015c009884a80af214405285df048a1f9c3f18057109211fc2f185b107da0d2c174844f10aa213c2cf85430681015e05285f50bd6049402b832701c625841a382ff05d60e2c1e8830e8063010c00180b308f202241f08001006201cc42540318006010c059802d07c220c40188835040a0e4404240898006010c059804b87c2003c02540738b1e03540c6404b808609bc13c4031802a001a016c043000602cc021886b108e003c1f0401386fa022442440038006010c009807b00fe00b4435887b10b621b412581890b2e04bc09988788027010c144860907c1000e021801300060a2430440138086017c1f04007800e20540038813000e010c0ca8043100e01ec1f0400787aa001c0188013000e010c07c80f7009600dc10080fe8027001c00680430026017e04184c48027010c07c80f710ca23b404881dd0bf6017a003c3d50026010c0ca80b3000e02842d883ed064a049a003c0430166) (ReplayFast.packedGroup 5 0x16340eb800b06a2001c264854b0006092c0e180350762001448f400f802a003416e80370b1a075c00583510992118c34e80170a96000c033802b05da24ec473800f126900ae41388131042003e12580348017005416e80370a96019c00b800b02121084003858d03ae06cc027400b801a0b7401b854b0006002c003858d03ae00ac007804d10f100ae1cb82090086066c0e0802b0b9a140c40c400b806e0304005804d013d00de00a8017006e208c00a8017013600de01b800910a600dc004827e806f005400682dd084200dc0018067007e012c26484630d1a0d440238095013a04fc471404b806e108400682dd0006152c1a1896d0b4a18cc033801302120ecc1cb82090b560254277846b1275011e49280fb129100fe00a800d00e6000c2a5834312da11d41338277021100de0338036801b00340368847007e0b740068007050500fe033800d11c201b40068847001a01d400a82dd007e205c2a580790006013402b886b012a011c48b8181009501e6006890c807f00f4033800d007e23c2025c003001a092c02583cf07d60efc195895280eb005c00a406d80da0034009828280db019c03681d280e7132423186a480db00541ca81630072000c006801701c201b2021c3970085000e03f854b05ba000c00d838280db019c00682a1008d015e02b886a80d7084c0ea406785ae0b72032c01b0539010e03f804280bf020407240218572008202dc4d300270b74001838300360b74001801307aa017c1c1806506ca0ecc239854b00fe1614084803d00b6091412981370a01016e033805b0b6214c419280e9015d019e1cb855906520f3c32580ae80cb05dc09a810c80c701340be858d027215b4142405f87f20cda010c4c708c60874010401385ba09741dd80ab0462004c4e7805982f2170c086404f80fe0512026c2dd00260b7400b8421003a05f415d85e48097091406780d101a603a404581bd0151011602f81c48077079c265823d0076075200ec9b902f20074086404384120ed201dc0eb054a170c1eb4035831e0cb412081510a4e16fc05381be8067043c088817b0b8500b604183008053178409b80fd137204a408f810e803b170c0bc81ec8033117c00ac2dd0027000c1c1401180060b72007c00b1049001619485ed0bee03d42d7862e80070b5c1d9800f0006001402184210b1a069c0be813d03e60a1c01a804e801f000c002804302260044021800f013e01ec02540118b1a03640d34003800a000a007c2c9000b003c210800504c20372003c29700d9001600782f7076610840028089001e11cc2678043010a02ac022807903f600b42ae83cf000e005400981a70256))) (q (q (ReplayFast.packedGroup 4 0x1aac176800d1271005e00a8017020d00ae0008098800b0b740028014804b178401981e700b1004600180010022025447c8815111a017c47d4011800224c4413893b00be2272002c011001e07a40088005002e0654009800d003600ac012801f066d0096000858b004a0a34498402b8062114419f4025800206b404c4011802e007c0018005066e0ca4009804100220f5400080650006000419b8041012a009440d8009109500961e98061003605fa008c00112622414413893b005a215a002c2f900c600040d3813502fa15b409c804d00260034145837f05ea084c00282570036112c064801f02420ef41d5872900ee0acc1e6805301e20c6a007c0330426095c0e6400d85ba086401d854c80170004493808300ce239c426803904e217c41b18419048a092c49d800b0026246c02489328017004c0c840018842004400083828007000c033836a8007019c476400185ba00042688003000b095c03540038002134404285e100b100061ea8015003610840058015001a0b741a884c908c61a7401b80070006019c00780010a12247c492805511c5000600a8017006e019c000804d02e500062a58015001a0b7401b80670006002c231801709921a741a8858d03ae00ac0128001000e00d44928949065200140c7829100d100d600682dd006e) (ReplayFast.packedGroup 3 0x3c1ea8083005e00240084001800200740cc8019004e07a40948689043a016a005c003007a007c19b802300560444005801b03d20f54041802f0012004c008402f804a114448d800710990096490800710a5002e00080030222007c01180ef007a0cdc015800b03760034012801b03320a341d58689039600b43cd87a702921f2a016c33705da00b443885d5126d002e0008003021a04ac08881d7007a007c19b80230056011401781950ae2170401882ed00161aa2018c0030002011401e802300ba00ca017c003007a007c19b80230056001c48d802f00be00c2019c19503be006c41a40318036223a016c023066e)) (q (ReplayFast.packedGroup 2 0x8bc2f489a70b7a01a4217807100de09b40b3827b004a189c22880c28003000c01e801f00560064005801b0002025c001817d004606540af83370ae217040a68185005205e400781bb001a00b414681b8801f008c0ca80110a9600841ea8051057e0422000c0030016006c01e801f066e008c01580010026) (q (ReplayFast.packedGroup 1 0x540028017000200f400f83370056002c48f8935000e0bb4428800903be006c44b400b80060b7400a8005002e00f400f8337090a063c196824105a6) (ReplayFast.packedGroup 0 0x2dd0202108400a801f066e00ac00083910036152a000c00305ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16250 : (runProg 6 (evenMask 217) (s16250,get4 s16250 0) p16250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h7 h34 h50 h66 h67 h71 h77 h98 h116 h122
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have good : Claims4 f s16250 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z6558 u34 34) u98 98) u122 122),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1370,(R u112 Z2376 112),Z3701⟩,⟨⟨(R u1 Z421 1),Z7274,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1548 96),(R u113 Z2725 113),Z4944⟩,⟨⟨Z883,(R (R (R Z7694 u34 34) u98 98) u122 122),Z883,Z883⟩,Z1899,Z3048,Z5073⟩,⟨Z1145,(R (R Z2186 u98 98) u122 122),Z3341,Z5368⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u71 71),(R (R Z6844 u34 34) u98 98),(R (R u67 Z139 67) u71 71),(R (R u67 Z139 67) u71 71)⟩,Z1409,(R u112 Z2430 112),Z3823⟩,⟨⟨Z519,Z7370,Z519,Z519⟩,(R u96 Z1600 96),Z2795,Z4970⟩,⟨⟨(R u67 Z968 67),(R (R (R Z7745 u34 34) u98 98) u122 122),(R u67 Z968 67),(R u67 Z968 67)⟩,(R Z1972 u98 98),Z3147,Z5193⟩,⟨(R Z1198 u71 71),Z2229,Z3430,Z5542⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6972 u34 34) u98 98),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1457 96),(R u112 Z2481 112),Z3870⟩,⟨⟨Z616,(R (R Z7530 u34 34) u98 98),Z616,Z616⟩,(R u96 Z1648 96),Z2870,Z4996⟩,⟨⟨(R Z1038 u116 116),(R (R Z7761 u34 34) u98 98),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z2028 u71 71),Z3248,Z5258⟩,⟨(R (R Z1278 u17 17) u57 57),(R u112 Z2279 112),Z3524,Z5666⟩⟩,⟨⟨⟨(R u7 Z314 7),Z7213,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1510,(R u113 Z2615 113),Z4928⟩,⟨⟨(R u77 Z705 77),(R (R Z7643 u34 34) u98 98),(R u77 Z705 77),(R u77 Z705 77)⟩,Z1808,Z2965,Z5020⟩,⟨Z1101,Z2083,(R u112 (R u96 Z3310 96) 112),Z5345⟩,⟨Z1333,Z2335,Z3615,Z6048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6757,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1376,(R u112 Z2386 112),Z3708⟩,⟨⟨Z479,(R (R Z7322 u34 34) u98 98),Z479,Z479⟩,(R u96 Z1558 96),(R u50 Z2747 50),Z4948⟩,⟨⟨Z920,(R Z7719 u116 116),Z920,Z920⟩,(R (R Z1923 u69 69) u97 97),Z3054,Z5078⟩,⟨(R u7 Z1160 7),Z2193,Z3372,Z5380⟩⟩,⟨⟨⟨Z154,Z6849,Z154,Z154⟩,Z1413,(R u112 Z2434 112),Z3829⟩,⟨⟨(R Z533 u3 3),Z7493,(R Z533 u3 3),(R Z533 u3 3)⟩,(R u96 Z1604 96),Z2827,Z4974⟩,⟨⟨(R Z984 u81 81),(R (R Z7749 u34 34) u98 98),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u7 Z1990 7),Z3155,Z5197⟩,⟨(R u96 Z1229 96),Z2238,Z3455,Z5546⟩⟩,⟨⟨⟨Z270,(R (R Z6993 u34 34) u98 98),Z270,Z270⟩,Z1477,(R u113 Z2512 113),Z4904⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z7578 u34 34) u98 98),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,(R u96 Z1658 96),(R u113 Z2933 113),Z5001⟩,⟨⟨Z1044,(R (R Z7765 u34 34) u98 98),Z1044,Z1044⟩,(R u48 Z2050 48),Z3259,Z5272⟩,⟨Z1284,(R u112 Z2286 112),Z3531,Z5710⟩⟩,⟨⟨⟨(R u7 (R Z323 u3 3) 7),Z7241,(R u7 (R Z323 u3 3) 7),(R u7 (R Z323 u3 3) 7)⟩,Z1519,(R u50 Z2640 50),Z4932⟩,⟨⟨Z724,(R (R Z7647 u34 34) u98 98),Z724,Z724⟩,Z1818,Z3006,Z5031⟩,⟨Z1122,(R (R Z2109 u33 33) u57 57),Z3321,Z5351⟩,⟨Z1341,(R u77 Z2339 77),Z3645,(R (R Z6064 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6808 u34 34) u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1395,(R u112 Z2390 112),Z3756⟩,⟨⟨Z498,(R (R Z7355 u34 34) u98 98),Z498,Z498⟩,Z1572,Z2774,Z4952⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z7735 u34 34) u98 98) u116 116),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z1953,(R Z3103 u116 116),Z5086⟩,⟨(R u7 Z1167 7),Z2204,Z3385,Z5403⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z6907 u34 34) u98 98),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u96 Z1440 96),(R u48 Z2463 48),Z3855⟩,⟨⟨(R u67 Z555 67),Z7514,(R u67 Z555 67),(R u67 Z555 67)⟩,(R u96 Z1608 96),Z2835,Z4981⟩,⟨⟨Z999,(R (R Z7753 u34 34) u98 98),Z999,Z999⟩,Z2006,(R Z3206 u122 122),Z5202⟩,⟨(R u96 Z1238 96),Z2242,Z3500,Z5564⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6997 u34 34) u98 98),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1499,(R u50 (R u49 Z2524 49) 50),Z4913⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R (R Z7593 u34 34) u98 98),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u113 Z2939 113),Z5012⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R (R Z7784 u116 116) u122 122),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,(R u112 Z2065 112),Z3264,Z5327⟩,⟨(R (R Z1304 u73 73) u81 81),Z2300,Z3559,Z5715⟩⟩,⟨⟨⟨(R u7 Z359 7),(R (R (R Z7251 u34 34) u98 98) u116 116),(R u7 Z359 7),(R u7 Z359 7)⟩,(R u32 Z1530 32),(R u113 Z2708 113),Z4936⟩,⟨⟨(R u77 Z766 77),Z7652,(R u77 Z766 77),(R u77 Z766 77)⟩,(R (R Z1867 u98 98) u116 116),(R (R Z3025 u51 51) u57 57),Z5035⟩,⟨Z1128,(R (R Z2134 u73 73) u97 97),Z3326,Z5357⟩,⟨(R Z1355 u122 122),(R u48 Z2349 48),Z3665,Z6180⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z6840 u34 34) u98 98),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1401,(R u48 Z2405 48),Z3763⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R (R Z7359 u34 34) u98 98) u122 122),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u32 Z1579 32),(R Z2783 u114 114),Z4966⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7741 u34 34) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z1960,Z3109,Z5128⟩,⟨Z1192,Z2217,Z3418,Z5466⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6951,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u96 Z1450 96),(R u112 Z2474 112),Z3860⟩,⟨⟨Z565,(R (R Z7526 u34 34) u98 98),Z565,Z565⟩,(R u96 Z1644 96),Z2839,Z4992⟩,⟨⟨Z1018,(R (R (R Z7757 u34 34) u98 98) u116 116),Z1018,Z1018⟩,Z2020,Z3222,Z5225⟩,⟨(R u96 Z1247 96),(R u112 Z2269 112),Z3506,Z5611⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7009,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1505,(R u50 (R u49 Z2531 49) 50),Z4924⟩,⟨⟨Z697,(R (R Z7633 u34 34) u98 98),Z697,Z697⟩,(R u67 Z1798 67),Z2959,Z5016⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z7800 u122 122),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,(R u112 Z2073 112),(R u48 (R u32 Z3284 32) 48),Z5334⟩,⟨Z1315,(R u77 Z2328 77),Z3566,Z6034⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z7255 u34 34) u98 98),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1534 32),(R u113 Z2718 113),Z4940⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7690 u34 34) u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1871,Z3043,Z5046⟩,⟨Z1138,(R Z2162 u34 34),Z3333,Z5363⟩,⟨(R Z1359 u122 122),(R u48 Z2360 48),Z3671,(R (R Z6362 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z6560 u34 34) u98 98) u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1372,(R u112 Z2377 112),Z3703⟩,⟨⟨(R u1 Z426 1),Z7292,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1549 96),(R u113 Z2726 113),Z4945⟩,⟨⟨(R u50 Z899 50),(R (R Z7695 u34 34) u98 98),(R u50 Z899 50),(R u50 Z899 50)⟩,(R (R Z1919 u69 69) u97 97),Z3049,Z5074⟩,⟨Z1147,(R (R Z2187 u98 98) u122 122),Z3351,Z5375⟩⟩,⟨⟨⟨Z141,(R (R (R Z6845 u34 34) u98 98) u122 122),Z141,Z141⟩,Z1410,(R u112 Z2431 112),Z3824⟩,⟨⟨Z522,Z7375,Z522,Z522⟩,(R u96 Z1601 96),Z2796,Z4971⟩,⟨⟨Z969,(R (R Z7746 u34 34) u98 98),Z969,Z969⟩,(R Z1976 u98 98),Z3152,Z5194⟩,⟨(R Z1199 u71 71),Z2230,Z3451,Z5543⟩⟩,⟨⟨⟨Z247,Z6974,Z247,Z247⟩,(R u96 Z1458 96),(R u112 Z2482 112),Z3875⟩,⟨⟨(R u77 Z647 77),Z7542,(R u77 Z647 77),(R u77 Z647 77)⟩,(R u96 Z1649 96),(R Z2891 u116 116),Z4997⟩,⟨⟨(R Z1040 u116 116),(R (R Z7762 u34 34) u98 98),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z2029 u71 71),Z3249,Z5269⟩,⟨(R (R Z1279 u17 17) u57 57),(R u112 Z2280 112),Z3525,Z5667⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z7217 u34 34) u98 98),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u77 Z1511 77),(R u113 Z2616 113),Z4929⟩,⟨⟨(R u77 Z706 77),(R (R Z7644 u34 34) u98 98),(R u77 Z706 77),(R u77 Z706 77)⟩,(R u67 Z1809 67),(R u50 Z2966 50),Z5021⟩,⟨Z1105,Z2084,Z3317,Z5346⟩,⟨Z1335,(R u77 Z2336 77),Z3617,(R (R Z6061 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6769 u34 34) u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1379,(R u112 Z2387 112),Z3710⟩,⟨⟨Z480,(R (R Z7333 u34 34) u98 98),Z480,Z480⟩,(R u96 Z1559 96),Z2750,Z4949⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z7723,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1924,Z3075,Z5080⟩,⟨Z1161,Z2200,Z3375,Z5390⟩⟩,⟨⟨⟨Z156,Z6865,Z156,Z156⟩,(R u32 Z1414 32),(R u112 Z2435 112),Z3830⟩,⟨⟨(R Z534 u3 3),(R (R Z7502 u34 34) u98 98),(R Z534 u3 3),(R Z534 u3 3)⟩,(R u96 Z1605 96),Z2829,Z4976⟩,⟨⟨Z989,(R (R Z7750 u34 34) u98 98),Z989,Z989⟩,(R u7 Z1993 7),Z3156,Z5198⟩,⟨(R u96 Z1232 96),Z2239,Z3456,Z5548⟩⟩,⟨⟨⟨Z272,(R (R Z6994 u34 34) u98 98),Z272,Z272⟩,Z1484,(R u113 Z2515 113),Z4905⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R (R Z7589 u34 34) u98 98),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,Z1765,(R u113 Z2934 113),Z5002⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R (R Z7766 u34 34) u98 98) u122 122),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,(R u112 Z2058 112),Z3260,Z5274⟩,⟨Z1287,(R u112 Z2287 112),Z3533,Z5711⟩⟩,⟨⟨⟨(R u7 (R Z326 u3 3) 7),(R (R Z7248 u34 34) u98 98),(R u7 (R Z326 u3 3) 7),(R u7 (R Z326 u3 3) 7)⟩,(R u32 Z1520 32),(R u50 Z2642 50),Z4933⟩,⟨⟨(R u7 Z741 7),(R (R Z7648 u34 34) u98 98),(R u7 Z741 7),(R u7 Z741 7)⟩,Z1826,Z3009,Z5032⟩,⟨Z1124,Z2110,Z3322,Z5353⟩,⟨Z1347,(R u77 Z2340 77),Z3649,Z6094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z6819 u34 34) u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1397,Z2401,Z3758⟩,⟨⟨Z504,(R (R (R Z7356 u34 34) u98 98) u116 116),Z504,Z504⟩,(R u32 Z1573 32),Z2775,Z4956⟩,⟨⟨Z936,(R (R Z7736 u34 34) u98 98),Z936,Z936⟩,Z1954,(R (R Z3104 u116 116) u122 122),Z5087⟩,⟨Z1178,Z2205,Z3388,Z5405⟩⟩,⟨⟨⟨(R Z165 u3 3),Z6915,(R Z165 u3 3),(R Z165 u3 3)⟩,(R u96 Z1444 96),(R u48 Z2471 48),Z3856⟩,⟨⟨(R u67 Z556 67),(R (R Z7522 u34 34) u98 98),(R u67 Z556 67),(R u67 Z556 67)⟩,Z1624,Z2836,Z4983⟩,⟨⟨Z1005,(R (R (R Z7754 u34 34) u98 98) u116 116),Z1005,Z1005⟩,Z2009,(R Z3207 u122 122),Z5203⟩,⟨(R u96 Z1241 96),(R u48 Z2243 48),Z3501,Z5588⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z6998 u34 34) u98 98) u122 122),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u77 Z1502 77),(R u50 (R u49 Z2526 49) 50),Z4921⟩,⟨⟨Z671,(R (R (R Z7594 u34 34) u98 98) u122 122),Z671,Z671⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z2942 u122 122),Z5013⟩,⟨⟨Z1070,Z7793,Z1070,Z1070⟩,(R u112 Z2067 112),(R u48 (R u32 Z3274 32) 48),Z5328⟩,⟨(R (R Z1305 u73 73) u81 81),Z2312,Z3560,Z5771⟩⟩,⟨⟨⟨(R u7 Z360 7),(R (R Z7252 u34 34) u98 98),(R u7 Z360 7),(R u7 Z360 7)⟩,(R u32 Z1531 32),(R u113 Z2712 113),Z4937⟩,⟨⟨(R Z775 u71 71),Z7660,(R Z775 u71 71),(R Z775 u71 71)⟩,(R (R Z1868 u98 98) u116 116),Z3037,Z5036⟩,⟨Z1131,(R (R Z2135 u73 73) u97 97),Z3327,Z5358⟩,⟨(R Z1356 u122 122),(R u48 Z2350 48),Z3666,(R (R Z6194 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z6841 u34 34) u98 98),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1402,(R u48 Z2409 48),Z3820⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z7360 u34 34) u98 98),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u32 Z1581 32),(R Z2785 u114 114),Z4967⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z7742 u34 34) u98 98) u116 116),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1966,Z3121,Z5138⟩,⟨(R Z1195 u71 71),Z2219,Z3424,Z5467⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6956 u122 122),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1451 96),(R u112 Z2475 112),Z3866⟩,⟨⟨Z567,(R (R Z7527 u34 34) u98 98),Z567,Z567⟩,(R u96 Z1645 96),Z2840,Z4993⟩,⟨⟨Z1027,(R (R (R Z7758 u34 34) u98 98) u116 116),Z1027,Z1027⟩,(R Z2025 u71 71),Z3234,Z5235⟩,⟨Z1254,(R u112 Z2273 112),Z3519,Z5612⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z7178 u34 34) u98 98),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1507,(R u113 Z2612 113),Z4925⟩,⟨⟨(R u77 Z702 77),(R Z7637 u116 116),(R u77 Z702 77),(R u77 Z702 77)⟩,Z1799,(R u50 Z2960 50),Z5017⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z7803 u116 116),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,(R u112 Z2074 112),(R u112 (R u96 Z3300 96) 112),Z5340⟩,⟨Z1316,Z2329,Z3589,Z6035⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z7256 u34 34) u98 98),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1535 32),(R u113 Z2719 113),Z4941⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7691 u34 34) u98 98) u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z1894 u33 33) u53 53),Z3044,Z5049⟩,⟨Z1139,Z2166,Z3335,Z5365⟩,⟨Z1360,(R u48 Z2361 48),Z3672,(R (R Z6364 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6721 u34 34) u98 98),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1374,(R u112 Z2378 112),Z3704⟩,⟨⟨Z473,(R (R Z7310 u34 34) u98 98),Z473,Z473⟩,(R u96 Z1556 96),Z2734,Z4946⟩,⟨⟨(R u50 Z902 50),(R (R Z7696 u34 34) u98 98),(R u50 Z902 50),(R u50 Z902 50)⟩,(R (R Z1920 u69 69) u97 97),Z3050,Z5075⟩,⟨Z1148,(R (R Z2188 u98 98) u122 122),Z3352,Z5376⟩⟩,⟨⟨⟨Z152,(R (R Z6846 u34 34) u98 98),Z152,Z152⟩,Z1411,(R u112 Z2432 112),Z3825⟩,⟨⟨Z524,Z7379,Z524,Z524⟩,(R u96 Z1602 96),(R (R Z2810 u51 51) u53 53),Z4972⟩,⟨⟨(R u67 Z970 67),(R (R Z7747 u34 34) u98 98),(R u67 Z970 67),(R u67 Z970 67)⟩,Z1977,Z3153,Z5195⟩,⟨(R Z1200 u71 71),Z2231,Z3452,Z5544⟩⟩,⟨⟨⟨Z266,(R (R Z6982 u34 34) u98 98),Z266,Z266⟩,Z1466,(R u112 Z2487 112),Z3880⟩,⟨⟨(R u77 Z648 77),Z7566,(R u77 Z648 77),(R u77 Z648 77)⟩,(R u96 Z1652 96),(R Z2892 u116 116),Z4999⟩,⟨⟨(R Z1041 u116 116),(R (R (R Z7763 u34 34) u98 98) u122 122),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u48 Z2032 48),Z3250,Z5270⟩,⟨(R (R Z1280 u17 17) u57 57),(R u112 Z2281 112),Z3528,Z5669⟩⟩,⟨⟨⟨(R u7 (R Z321 u3 3) 7),(R (R Z7228 u34 34) u98 98),(R u7 (R Z321 u3 3) 7),(R u7 (R Z321 u3 3) 7)⟩,(R u77 Z1512 77),(R u113 Z2617 113),Z4930⟩,⟨⟨Z715,(R (R Z7645 u34 34) u98 98),Z715,Z715⟩,(R u67 Z1811 67),Z2999,Z5029⟩,⟨Z1116,(R (R Z2107 u33 33) u57 57),Z3319,Z5347⟩,⟨Z1336,(R u77 Z2337 77),Z3618,(R (R Z6062 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6772,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1380,(R u112 Z2388 112),Z3733⟩,⟨⟨Z484,(R (R Z7343 u34 34) u98 98),Z484,Z484⟩,(R u96 Z1560 96),(R u50 Z2753 50),Z4950⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7733 u34 34) u98 98),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z1934,Z3077,Z5082⟩,⟨(R u7 Z1162 7),Z2202,Z3378,Z5394⟩⟩,⟨⟨⟨(R Z162 u3 3),Z6903,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u32 Z1420 32),(R u112 Z2436 112),Z3852⟩,⟨⟨(R Z536 u3 3),Z7504,(R Z536 u3 3),(R Z536 u3 3)⟩,(R u96 Z1606 96),Z2833,Z4978⟩,⟨⟨Z992,(R (R (R Z7751 u34 34) u98 98) u122 122),Z992,Z992⟩,(R u7 Z1996 7),Z3157,Z5200⟩,⟨(R u96 Z1235 96),Z2240,Z3467,Z5549⟩⟩,⟨⟨⟨Z293,(R (R (R Z6995 u34 34) u98 98) u116 116),Z293,Z293⟩,(R Z1489 u13 13),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z4907⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R Z7590 u34 34) u98 98),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,Z1770,(R u113 Z2936 113),Z5004⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R (R (R Z7767 u34 34) u98 98) u122 122),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,(R u112 Z2061 112),Z3261,Z5317⟩,⟨(R (R Z1301 u73 73) u81 81),Z2292,Z3555,Z5712⟩⟩,⟨⟨⟨Z353,(R (R Z7249 u34 34) u98 98),Z353,Z353⟩,(R u32 Z1521 32),(R u50 Z2644 50),Z4934⟩,⟨⟨(R u7 Z742 7),(R (R (R Z7649 u34 34) u98 98) u122 122),(R u7 Z742 7),(R u7 Z742 7)⟩,Z1828,Z3018,Z5033⟩,⟨Z1126,(R (R Z2131 u73 73) u97 97),Z3323,Z5355⟩,⟨Z1350,(R u77 Z2341 77),Z3651,Z6096⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z6829 u34 34) u98 98),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1398,(R u48 Z2402 48),Z3759⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z7357 u34 34) u98 98),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u32 Z1576 32),Z2776,Z4958⟩,⟨⟨Z941,(R (R (R Z7738 u34 34) u98 98) u122 122),Z941,Z941⟩,Z1958,Z3105,Z5092⟩,⟨Z1181,Z2208,Z3390,Z5416⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R Z6922 u34 34) u98 98),(R u67 Z173 67),(R u67 Z173 67)⟩,(R u96 Z1445 96),(R u112 Z2472 112),Z3857⟩,⟨⟨(R u67 Z558 67),(R (R Z7523 u34 34) u98 98),(R u67 Z558 67),(R u67 Z558 67)⟩,(R u32 Z1642 32),Z2837,Z4985⟩,⟨⟨Z1016,(R (R (R Z7755 u34 34) u98 98) u116 116),Z1016,Z1016⟩,Z2014,(R Z3210 u122 122),Z5205⟩,⟨(R u96 Z1244 96),(R u48 Z2248 48),Z3503,Z5592⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6999 u34 34) u98 98),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1503,(R u50 (R u49 Z2527 49) 50),Z4922⟩,⟨⟨(R Z692 u13 13),(R (R Z7595 u34 34) u98 98),(R Z692 u13 13),(R Z692 u13 13)⟩,Z1796,(R u50 Z2957 50),Z5014⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z7797 u116 116),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,(R u112 Z2070 112),(R u48 (R u32 Z3280 32) 48),Z5330⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z2318 u13 13),Z3561,Z5776⟩⟩,⟨⟨⟨Z392,(R (R Z7253 u34 34) u98 98),Z392,Z392⟩,(R u32 Z1532 32),(R u113 Z2713 113),Z4938⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7688 u34 34) u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z1869 u116 116),Z3038,Z5042⟩,⟨Z1133,Z2146,Z3328,Z5360⟩,⟨(R Z1357 u122 122),(R u48 Z2352 48),Z3668,(R (R Z6196 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R (R Z6842 u34 34) u98 98) u116 116),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1404,(R u112 Z2428 112),Z3821⟩,⟨⟨Z512,(R (R Z7361 u34 34) u98 98),Z512,Z512⟩,(R u32 Z1582 32),(R Z2786 u114 114),Z4968⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7743 u34 34) u98 98),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1970,(R (R Z3130 u53 53) u57 57),Z5154⟩,⟨Z1196,Z2223,Z3425,Z5470⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6957,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u96 Z1452 96),(R u112 Z2477 112),Z3868⟩,⟨⟨Z612,(R (R (R Z7528 u34 34) u98 98) u122 122),Z612,Z612⟩,(R u96 Z1646 96),Z2841,Z4994⟩,⟨⟨Z1029,(R (R Z7759 u34 34) u98 98),Z1029,Z1029⟩,(R Z2026 u71 71),Z3235,Z5237⟩,⟨Z1255,(R u112 Z2274 112),Z3521,Z5653⟩⟩,⟨⟨⟨(R u7 Z309 7),Z7181,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u77 Z1508 77),(R u113 Z2613 113),Z4926⟩,⟨⟨(R u77 Z703 77),Z7639,(R u77 Z703 77),(R u77 Z703 77)⟩,(R u67 Z1800 67),Z2962,Z5018⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z7820 u116 116) u122 122),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,(R u112 Z2076 112),(R u112 (R u96 Z3306 96) 112),Z5342⟩,⟨Z1317,(R u77 Z2330 77),Z3613,Z6036⟩⟩,⟨⟨⟨(R u1 Z415 1),Z7258,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 Z1546 96),(R u113 Z2720 113),Z4942⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7692 u34 34) u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z1896 u33 33) u53 53),Z3046,Z5055⟩,⟨Z1140,Z2169,Z3337,Z5366⟩,⟨Z1362,(R u48 Z2362 48),Z3677,(R (R (R Z6546 u34 34) u98 98) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R Z6754 u34 34) u98 98),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,Z1375,(R u112 Z2385 112),Z3706⟩,⟨⟨Z474,Z7312,Z474,Z474⟩,(R u96 Z1557 96),(R u50 Z2746 50),Z4947⟩,⟨⟨(R u50 Z903 50),(R Z7699 u116 116),(R u50 Z903 50),(R u50 Z903 50)⟩,(R (R Z1922 u69 69) u97 97),Z3051,Z5076⟩,⟨Z1149,Z2189,Z3357,Z5379⟩⟩,⟨⟨⟨Z153,(R (R Z6847 u34 34) u98 98),Z153,Z153⟩,Z1412,(R u112 Z2433 112),Z3827⟩,⟨⟨Z531,(R (R Z7491 u34 34) u98 98),Z531,Z531⟩,(R u96 Z1603 96),(R (R Z2813 u51 51) u53 53),Z4973⟩,⟨⟨(R u67 Z979 67),(R (R (R Z7748 u34 34) u98 98) u116 116),(R u67 Z979 67),(R u67 Z979 67)⟩,Z1989,Z3154,Z5196⟩,⟨(R u32 Z1221 32),Z2237,Z3454,Z5545⟩⟩,⟨⟨⟨Z269,(R (R Z6992 u34 34) u98 98),Z269,Z269⟩,Z1471,(R u113 Z2511 113),Z3881⟩,⟨⟨(R u77 Z654 77),(R (R Z7568 u34 34) u98 98),(R u77 Z654 77),(R u77 Z654 77)⟩,(R u96 Z1654 96),(R u113 Z2930 113),Z5000⟩,⟨⟨Z1042,(R (R Z7764 u34 34) u98 98),Z1042,Z1042⟩,(R u48 Z2041 48),Z3255,Z5271⟩,⟨Z1281,(R u112 Z2285 112),Z3530,Z5671⟩⟩,⟨⟨⟨(R u7 (R Z322 u3 3) 7),(R (R Z7238 u34 34) u98 98),(R u7 (R Z322 u3 3) 7),(R u7 (R Z322 u3 3) 7)⟩,Z1514,(R Z2626 u116 116),Z4931⟩,⟨⟨Z723,(R (R (R Z7646 u34 34) u98 98) u116 116),Z723,Z723⟩,(R Z1812 u97 97),Z3005,Z5030⟩,⟨Z1121,(R (R Z2108 u33 33) u57 57),Z3320,Z5349⟩,⟨Z1338,Z2338,Z3644,(R (R Z6063 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6796 u34 34) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1390,(R u112 Z2389 112),Z3741⟩,⟨⟨Z497,(R (R Z7354 u34 34) u98 98),Z497,Z497⟩,(R u96 Z1561 96),Z2754,Z4951⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7734 u34 34) u98 98),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R Z1950 u34 34),(R (R Z3100 u116 116) u122 122),Z5085⟩,⟨(R u7 Z1164 7),Z2203,Z3384,Z5397⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6905,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u32 Z1426 32),(R u112 Z2437 112),Z3854⟩,⟨⟨(R Z538 u3 3),(R (R Z7512 u34 34) u98 98),(R Z538 u3 3),(R Z538 u3 3)⟩,(R u96 Z1607 96),Z2834,Z4979⟩,⟨⟨Z993,(R (R Z7752 u34 34) u98 98),Z993,Z993⟩,Z2004,Z3193,Z5201⟩,⟨(R u96 Z1236 96),Z2241,Z3498,Z5563⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6996 u34 34) u98 98),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u77 Z1498 77),(R u50 (R u49 Z2523 49) 50),Z4911⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R (R (R Z7591 u34 34) u98 98) u116 116),(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u113 Z2937 113),Z5006⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R (R Z7768 u34 34) u98 98),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,(R u112 Z2064 112),Z3262,Z5319⟩,⟨(R Z1302 u81 81),Z2295,Z3557,Z5714⟩⟩,⟨⟨⟨(R u7 Z354 7),(R (R Z7250 u34 34) u98 98),(R u7 Z354 7),(R u7 Z354 7)⟩,(R u32 Z1522 32),Z2648,Z4935⟩,⟨⟨(R Z747 u13 13),(R (R Z7650 u34 34) u98 98),(R Z747 u13 13),(R Z747 u13 13)⟩,(R Z1866 u98 98),(R (R Z3023 u51 51) u57 57),Z5034⟩,⟨Z1127,(R (R Z2133 u73 73) u97 97),Z3325,Z5356⟩,⟨Z1354,Z2342,Z3663,Z6178⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z6839 u34 34) u98 98),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1399,(R u48 Z2404 48),Z3760⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z7358 u34 34) u98 98),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u32 Z1577 32),(R Z2782 u114 114),Z4960⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z7740 u34 34) u98 98),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z1959,Z3108,Z5105⟩,⟨Z1189,Z2209,Z3417,Z5454⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6949 u34 34) u98 98),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u96 Z1446 96),(R u112 Z2473 112),Z3859⟩,⟨⟨(R Z561 u73 73),(R (R (R Z7525 u34 34) u98 98) u116 116),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u96 Z1643 96),Z2838,Z4991⟩,⟨⟨Z1017,(R (R (R (R Z7756 u34 34) u98 98) u116 116) u122 122),Z1017,Z1017⟩,Z2015,Z3211,Z5212⟩,⟨(R u96 Z1245 96),(R u48 Z2254 48),Z3505,Z5610⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z7000 u34 34) u98 98),(R u7 Z302 7),(R u7 Z302 7)⟩,(R u77 Z1504 77),(R u50 (R u49 Z2529 49) 50),Z4923⟩,⟨⟨(R Z693 u13 13),(R (R Z7596 u34 34) u98 98),(R Z693 u13 13),(R Z693 u13 13)⟩,Z1797,Z2958,Z5015⟩,⟨⟨(R Z1090 u81 81),Z7799,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R u112 Z2071 112),(R u48 (R u32 Z3283 32) 48),Z5332⟩,⟨Z1307,Z2327,Z3564,Z5787⟩⟩,⟨⟨⟨(R Z404 u71 71),(R (R (R Z7254 u34 34) u98 98) u122 122),(R Z404 u71 71),(R Z404 u71 71)⟩,(R u32 Z1533 32),(R u113 Z2714 113),Z4939⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7689 u34 34) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z1870 u98 98) u116 116),Z3042,Z5044⟩,⟨Z1134,(R Z2158 u34 34),Z3331,Z5362⟩,⟨(R Z1358 u122 122),(R u48 Z2359 48),Z3670,Z6228⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z6843 u34 34) u98 98),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1407,(R u112 Z2429 112),Z3822⟩,⟨⟨Z518,Z7363,Z518,Z518⟩,(R u96 Z1599 96),Z2787,Z4969⟩,⟨⟨Z967,(R (R Z7744 u34 34) u98 98),Z967,Z967⟩,(R Z1971 u98 98),Z3145,Z5156⟩,⟨(R Z1197 u71 71),Z2226,Z3427,Z5511⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6961 u34 34) u98 98),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u96 Z1456 96),(R u112 Z2478 112),Z3869⟩,⟨⟨Z613,(R (R Z7529 u34 34) u98 98),Z613,Z613⟩,(R u96 Z1647 96),Z2866,Z4995⟩,⟨⟨Z1036,(R (R (R Z7760 u34 34) u98 98) u122 122),Z1036,Z1036⟩,(R Z2027 u71 71),Z3236,Z5241⟩,⟨(R Z1275 u17 17),(R u112 Z2275 112),Z3522,Z5665⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z7205 u34 34) u98 98),(R u7 Z310 7),(R u7 Z310 7)⟩,(R u77 Z1509 77),(R u113 Z2614 113),Z4927⟩,⟨⟨(R u77 Z704 77),(R Z7640 u122 122),(R u77 Z704 77),(R u77 Z704 77)⟩,(R u67 Z1801 67),(R u50 Z2964 50),Z5019⟩,⟨Z1095,Z2079,(R u112 (R u96 Z3309 96) 112),Z5344⟩,⟨Z1328,(R u77 Z2334 77),Z3614,Z6046⟩⟩,⟨⟨⟨(R u1 Z420 1),Z7265,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1547 96),(R u113 Z2724 113),Z4943⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7693 u34 34) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z1897 u33 33) u53 53),Z3047,Z5057⟩,⟨Z1142,(R (R Z2183 u98 98) u122 122),Z3339,Z5367⟩,⟨Z1363,(R u112 Z2375 112),Z3699,(R (R (R Z6548 u34 34) u98 98) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16250 ok16250)
