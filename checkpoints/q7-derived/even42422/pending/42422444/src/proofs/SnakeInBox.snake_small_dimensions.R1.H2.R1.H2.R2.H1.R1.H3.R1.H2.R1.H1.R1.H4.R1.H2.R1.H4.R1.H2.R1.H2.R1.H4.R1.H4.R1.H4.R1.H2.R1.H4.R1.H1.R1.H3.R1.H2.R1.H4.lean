import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s19027 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1098962979258581012) (lf 1138821) (lf 1138821)) (lf 1614019) (lf 138554573144268) (lf 9371720694350722990108)) (node (node (lf 14026940557) (lf 1071939182068645910) (lf 14026940557) (lf 14026940557)) (lf 114912858300615) (lf 140204713140467) (lf 9371927876426256826426)) (node (node (lf 999887088878043286) (lf 1071946878650040356) (lf 999887088878043286) (lf 999887088878043286)) (lf 47834326425623) (lf 3227955) (lf 909815645750247450)) (node (node (lf 134702591025317) (lf 9224480015829785559082) (lf 134702591025317) (lf 134702591025317)) (lf 14832853197) (lf 3416479) (lf 9002749775282748817420))) (node (node (node (lf 10268844165) (lf 1098971775351734292) (lf 10268844165) (lf 10268844165)) (lf 1468220762757857351) (lf 16577896691) (lf 8043735265026314502172)) (node (node (lf 5838725143) (lf 9076897045045469675542) (lf 5838725143) (lf 5838725143)) (lf 7583965201) (lf 16980598973) (lf 1157540562351046668)) (node (node (lf 11544076420) (lf 9224263839749136498724) (lf 11544076420) (lf 11544076420)) (lf 9076798001593970114710) (lf 3195211) (lf 1157562554194542628)) (node (node (lf 1515673) (lf 1098989367538040882) (lf 1515673) (lf 1515673)) (lf 14967038159) (lf 981891933633462330) (lf 7748524300655548481548))) (node (node (node (lf 13624500363) (lf 1071965570347876372) (lf 13624500363) (lf 13624500363)) (lf 1777865) (lf 139104933028021) (lf 9150422816960100646942)) (node (node (lf 1270064576834273307) (lf 891797393312727066) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 120410819158163) (lf 1056881) (lf 88521021014036)) (node (node (lf 12684992683) (lf 891806189405749290) (lf 12684992683) (lf 12684992683)) (lf 67626206978075) (lf 3375457) (lf 909834887673495620)) (node (node (lf 137451571470506) (lf 7748542345840383574084) (lf 137451571470506) (lf 137451571470506)) (lf 1777825) (lf 9371720687753653223440) (lf 738668407570071566))) (node (node (node (lf 7527046280383705464964) (lf 8781388851895389683734) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12249052440094493458444) (lf 16577880279) (lf 7822257255745224917044)) (node (node (lf 85837127663781805736280076) (lf 9076689881661633511450) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 102762974726248130400518164) (lf 3424537) (lf 88520752775190)) (node (node (lf 3288670225) (lf 9002902914162754109482) (lf 3288670225) (lf 3288670225)) (lf 138003407790235) (lf 3539313) (lf 1126015366369067090)) (node (node (lf 12685058221) (lf 9002920943954426413126) (lf 12685058221) (lf 12685058221)) (lf 1925323) (lf 8043618169236979400728) (lf 9002893891570336563214)))) (node (node (node (node (lf 1597579) (lf 891802890870751252) (lf 1597579) (lf 1597579)) (lf 1613893) (lf 138554572898476) (lf 8043591149838238384156)) (node (node (lf 14161240211) (lf 7305793441184017317910) (lf 14161240211) (lf 14161240211)) (lf 113813078204559) (lf 9372081034555501134042) (lf 725157614727577612)) (node (node (lf 270367) (lf 7305793448880598712356) (lf 270367) (lf 270367)) (lf 119311441748167) (lf 3391797) (lf 1098966830100152346)) (node (node (lf 134152768102564) (lf 1071964470836232242) (lf 134152768102564) (lf 134152768102564)) (lf 16980353237) (lf 3359103) (lf 9002776796880513089548))) (node (node (node (lf 13422952580) (lf 108856349179924) (lf 13422952580) (lf 13422952580)) (lf 117661167575234) (lf 16577880275) (lf 9371927859933582409756)) (node (node (lf 14429642899) (lf 7305649328194964455450) (lf 14429642899) (lf 14429642899)) (lf 14027448465) (lf 69827243729007) (lf 725162012908371982)) (node (node (lf 19998801963) (lf 9076707901557701165092) (lf 19998801963) (lf 19998801963)) (lf 8120901657) (lf 3342667) (lf 909820594022334506)) (node (node (lf 33539064487979) (lf 1098993765584617522) (lf 33539064487979) (lf 33539064487979)) (lf 14966972575) (lf 6346364587667236257808) (lf 9224263826554996965388))) (node (node (node (lf 42334217707533) (lf 945866977925742612) (lf 42334217707533) (lf 42334217707533)) (lf 181425459003467) (lf 1135043461982863540) (lf 8855419026968287068190)) (node (node (lf 6862900449933387776138) (lf 1107970178647736346) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8043744303020015894674) (lf 2105585) (lf 10804936724)) (node (node (lf 11611185293) (lf 1107978974740758570) (lf 11611185293) (lf 11611185293)) (lf 67626072694811) (lf 3490145) (lf 1126007669787672644)) (node (node (lf 4094124085) (lf 9224281871739832057924) (lf 4094124085) (lf 4094124085)) (lf 1925315) (lf 8043618164838932889616) (lf 7748371179367729233934))) (node (node (node (lf 1171471) (lf 765694403380854806) (lf 1171471) (lf 1171471)) (lf 13758980293) (lf 16712130777) (lf 7896134304032744914996)) (node (node (lf 846764701413228684) (lf 7231889378995314442276) (lf 846764701413228684) (lf 846764701413228684)) (lf 134705007206611) (lf 3277083) (lf 945844442500841494)) (node (node (lf 16174686381) (lf 8781559999676346351658) (lf 16174686381) (lf 16174686381)) (lf 9224371956933029609626) (lf 3424633) (lf 7231763265011608305676)) (node (node (lf 16980091053) (lf 9224444002425929318470) (lf 16980091053) (lf 16980091053)) (lf 16040943787) (lf 7526983236581629083676) (lf 765694402843820052)))) (node (node (node (node (lf 1351813) (lf 1098968476816801812) (lf 1351813) (lf 1351813)) (lf 112713432342661) (lf 17114718415) (lf 8043618171436002656284)) (node (node (lf 46732801155093) (lf 9224254824853300346902) (lf 46732801155093) (lf 46732801155093)) (lf 8781650092566125297862) (lf 9372076526007534436538) (lf 738678858970333196)) (node (node (lf 1319071) (lf 9002893903664964468772) (lf 1319071) (lf 1319071)) (lf 135804116164807) (lf 3473729) (lf 90170758414372)) (node (node (lf 2023609) (lf 909835981346619442) (lf 2023609) (lf 2023609)) (lf 8523604059) (lf 878288799225069596) (lf 1107962482066341900))) (node (node (node (lf 10403029131) (lf 135247849472020) (lf 10403029131) (lf 10403029131)) (lf 119310502125765) (lf 8389599349) (lf 8043555122140730982430)) (node (node (lf 14563877015) (lf 9002749782979330211866) (lf 14563877015) (lf 14563877015)) (lf 16174948553) (lf 9445881521099734106334) (lf 88520215904270)) (node (node (lf 15772115115) (lf 9076743930354720194596) (lf 15772115115) (lf 15772115115)) (lf 14564384921) (lf 3227987) (lf 107762944606258)) (node (node (lf 67623924949035) (lf 1126034055449444402) (lf 67623924949035) (lf 67623924949035)) (lf 1827037) (lf 7600761199080276983824) (lf 9076743917160580661260))) (node (node (node (lf 1207006484530167821) (lf 6051225692985136201750) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 8634058124478226456770) (lf 2023543) (lf 1144013269854748712)) (node (node (lf 8043618172539877081226) (lf 8781532969282489057306) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1744981) (lf 3482023) (lf 108860308766740)) (node (node (lf 1450127) (lf 7748515309948968140842) (lf 1450127) (lf 1450127)) (lf 138003542139035) (lf 3260783) (lf 1098987171535028294)) (node (node (lf 4094074909) (lf 9224317900536851087428) (lf 4094074909) (lf 4094074909)) (lf 565285) (lf 6346382606463792283672) (lf 9224110705267177717774))) (node (node (node (lf 13892722831) (lf 7748398205363540017174) (lf 13892722831) (lf 13892722831)) (lf 121509793800333) (lf 2056315) (lf 8043699252721969889338)) (node (node (lf 17044242358287) (lf 8781415881189735350308) (lf 17044242358287) (lf 17044242358287)) (lf 9003002018649834406084) (lf 3457321) (lf 1125988427595989014)) (node (node (lf 20535787571) (lf 8781596028473365381162) (lf 20535787571) (lf 20535787571)) (lf 6241869901) (lf 3187075) (lf 675616913275142156)) (node (lf 8523341855) (lf 16175161549) (lf 9150296715071022415900) (lf 1071939182068416532)))) (node (node (node (node (lf 13221798021) (lf 882798990016725012) (lf 13221798021) (lf 13221798021)) (lf 954873085387358340) (lf 1657395039200477232) (lf 9371783744745506291740)) (node (node (lf 1237015) (lf 9002920917566147346454) (lf 1237015) (lf 1237015)) (lf 8781650092566125265038) (lf 14020102025499227422780) (lf 882794047046451212)) (node (node (lf 1351717) (lf 7748524313849688014884) (lf 1351717) (lf 1351717)) (lf 9076798002144061571270) (lf 3178821) (lf 909817295487451172)) (node (node (lf 8120639541) (lf 1107994367903711282) (lf 8120639541) (lf 8120639541)) (lf 14967070935) (lf 878304192522305566) (lf 9002893890470824935436))) (node (node (node (lf 11476787339) (lf 1098986069003108372) (lf 11476787339) (lf 11476787339)) (lf 1646791) (lf 8389566517) (lf 7527109338470707314718)) (node (node (lf 50029859676187) (lf 7305676349792728727578) (lf 50029859676187) (lf 50029859676187)) (lf 185823237144659) (lf 1153061708850118878) (lf 945844441963970574)) (node (node (lf 11068316686594672508940) (lf 9076897052742051069988) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 16711885001) (lf 3424597) (lf 130852689133618)) (node (node (lf 138001394393259) (lf 8781541999571487998020) (lf 138001394393259) (lf 138001394393259)) (lf 1810649) (lf 6346391609265000529936) (lf 7231799294908138962958))) (node (node (node (lf 112710479093893) (lf 7231862349700968775702) (lf 112710479093893) (lf 112710479093893)) (lf 8634058124478159274122) (lf 140204444672243) (lf 7527109346167288709164)) (node (node (lf 51129237069845) (lf 7453376403172240179226) (lf 51129237069845) (lf 51129237069845)) (lf 46734814781461) (lf 3260685) (lf 137449758998548)) (node (node (lf 16040419471) (lf 9224254835848416624682) (lf 16040419471) (lf 16040419471)) (lf 138003676356763) (lf 3408241) (lf 1098989370558283850)) (node (node (lf 8389107741) (lf 9076897070334237114436) (lf 8389107741) (lf 8389107741)) (lf 1966280) (lf 6862900447727854010392) (lf 7305793436785970806798))) (node (node (node (lf 10035389090458612408334) (lf 9224137731262988501014) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 61028197556295) (lf 69827243499579) (lf 8043735281518988918842)) (node (node (lf 86441664369572614550798350) (lf 882795691481907236) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1098999269653364932) (lf 3309867) (lf 765700457674129434)) (node (node (lf 64324987412517) (lf 9003083058147849257002) (lf 64324987412517) (lf 64324987412517)) (lf 8389369933) (lf 3309947) (lf 7231817308207136849932)) (node (lf 1515697) (lf 16980517069) (lf 6862963500321660567580) (lf 84665750994964))))) (node (node (node (node (node (lf 1204357) (lf 765702099425329172) (lf 1204357) (lf 1204357)) (lf 1630403) (lf 138554573144236) (lf 6862999529118679597084)) (node (node (lf 7674638256168252850316) (lf 1098960780235522070) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 114912858300559) (lf 139105067032763) (lf 8043708269816829296716)) (node (node (lf 999887088878043278) (lf 1098968476816916516) (lf 999887088878043278) (lf 999887088878043278)) (lf 65426781003799) (lf 3277107) (lf 945844442769276954)) (node (node (lf 103366442524836) (lf 891820483057057842) (lf 103366442524836) (lf 103366442524836)) (lf 16980353243) (lf 3441021) (lf 9076536751577721241612))) (node (node (node (lf 13490069637) (lf 1107978974740693012) (lf 13490069637) (lf 13490069637)) (lf 118211393167559) (lf 16846332147) (lf 8855419025868775440412)) (node (node (lf 10268893331) (lf 6272631660065350516762) (lf 10268893331) (lf 10268893331)) (lf 14027448525) (lf 16980549821) (lf 1098966829160628236)) (node (node (lf 12080947332) (lf 7748542328248197529636) (lf 12080947332) (lf 12080947332)) (lf 5973401685) (lf 3244363) (lf 93469293297706)) (node (node (lf 2039993) (lf 1107996566926999602) (lf 2039993) (lf 2039993)) (lf 17114587351) (lf 981897981551394894) (lf 8781541968785162420236))) (node (node (node (lf 1155085) (lf 1098987168514752532) (lf 1155085) (lf 1155085)) (lf 1663051) (lf 136905641074869) (lf 9297996769550045495326)) (node (node (lf 1270064576834289691) (lf 909811792090644506) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 133605361377491) (lf 2105599) (lf 90170758299668)) (node (node (lf 11611234445) (lf 909820588183666730) (lf 11611234445) (lf 11611234445)) (lf 67626341195803) (lf 3408225) (lf 945863684692525124)) (node (node (lf 137451571470490) (lf 8781560013969997512772) (lf 137451571470490) (lf 137451571470490)) (lf 1712289) (lf 7822230214356251344912) (lf 7231862345302922264590))) (node (node (node (lf 7527046286980976582794) (lf 9002749780780306956310) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 114912724082885) (lf 2039929) (lf 7896044232040197341236)) (node (node (lf 85837127663781805736230924) (lf 9224263834251578359834) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 119311307530437) (lf 3490073) (lf 882794047717539862)) (node (node (lf 7583703057) (lf 9076689890457726533674) (lf 7583703057) (lf 7583703057)) (lf 9224371956933029675210) (lf 3211639) (lf 1099009161767583854)) (node (node (lf 12685058205) (lf 9224281872839343685702) (lf 12685058205) (lf 12685058205)) (lf 1925291) (lf 6346391615862070296604) (lf 9076680867865308987406)))) (node (node (node (node (lf 1597587) (lf 909817289648668692) (lf 1597587) (lf 1597587)) (lf 5167980613) (lf 1957999) (lf 7527109337371195686940)) (node (node (lf 115459056910483) (lf 7453367393773962166294) (lf 115459056910483) (lf 115459056910483)) (lf 122609439694991) (lf 9372081034555501134010) (lf 88520081440780)) (node (node (lf 270365) (lf 7453367401470543560740) (lf 270365) (lf 270365)) (lf 119311441748119) (lf 3350935) (lf 1107974029354909722)) (node (node (lf 134153036538020) (lf 1098986069003108402) (lf 134153036538020) (lf 134153036538020)) (lf 14832803997) (lf 3383707) (lf 882782497342373900))) (node (node (node (lf 13423018116) (lf 111055640870932) (lf 13423018116) (lf 13423018116)) (lf 117661570228418) (lf 16846315731) (lf 981871586225487902)) (node (node (lf 963857191877664914) (lf 7453223280784909303834) (lf 963857191877664914) (lf 963857191877664914)) (lf 14027432137) (lf 69827243663455) (lf 725164211931660302)) (node (node (lf 163831125213227) (lf 9224281854147646013476) (lf 163831125213227) (lf 163831125213227)) (lf 14564384981) (lf 3391821) (lf 945849391041364010)) (node (node (lf 67624059232283) (lf 1126015363751493682) (lf 67624059232283) (lf 67624059232283)) (lf 778329) (lf 7526956208386795044880) (lf 7748542315054057996300))) (node (node (node (lf 42334217805837) (lf 1071972167417741332) (lf 42334217805837) (lf 42334217805837)) (lf 181425459019851) (lf 1117027414004367540) (lf 9150566932148176764958)) (node (node (lf 8043492070650799079562) (lf 7305793443383040573466) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8929188018558074372242) (lf 3219847) (lf 107762944606228)) (node (node (lf 12684992653) (lf 1125993373518676010) (lf 12684992653) (lf 12684992653)) (lf 67626072629275) (lf 3514795) (lf 909835987185123398)) (node (node (lf 4094124077) (lf 8781596042767016542276) (lf 4094124077) (lf 4094124077)) (lf 16242262210) (lf 8043708236831480463376) (lf 8781388847497343172622))) (node (node (node (lf 2080514063) (lf 7231889371298733047830) (lf 2080514063) (lf 2080514063)) (lf 112713566560397) (lf 16712114393) (lf 8043708256622689763380)) (node (node (lf 990879889489084556) (lf 7305676355290286866468) (lf 990879889489084556) (lf 990879889489084556)) (lf 134704470319301) (lf 3293467) (lf 1071945232067444758)) (node (node (lf 16174686353) (lf 9002920928561263624234) (lf 16174686353) (lf 16174686353)) (lf 9224362949183415074970) (lf 3449251) (lf 891789696731086860)) (node (node (lf 16980091037) (lf 9224471024023693590598) (lf 16980091037) (lf 16980091037)) (lf 16846250187) (lf 7822131141761518780444) (lf 82466727706644)))) (node (node (node (node (lf 1613957) (lf 1107975676205760532) (lf 1613957) (lf 1613957)) (lf 117111747289221) (lf 1144046262788374734) (lf 8855274910680699322396)) (node (node (lf 46732801187861) (lf 7453376400973216923670) (lf 46732801187861) (lf 46732801187861)) (lf 8191291231262545068174) (lf 2072701) (lf 1157515273583230988)) (node (node (lf 1319069) (lf 9076680879959936892964) (lf 1319069) (lf 1319069)) (lf 118211661586583) (lf 3506497) (lf 882795697723179044)) (node (node (lf 2023575) (lf 945864778902454322) (lf 2023575) (lf 2023575)) (lf 6376087583) (lf 878304192388087836) (lf 7305793435686459179020))) (node (node (node (lf 11476770955) (lf 891820483057057812) (lf 11476770955) (lf 11476770955)) (lf 13490512069) (lf 68727597867061) (lf 6862999530218191224862)) (node (node (lf 972878685320454294) (lf 9076536759274302636058) (lf 972878685320454294) (lf 972878685320454294)) (lf 16174948497) (lf 1153061709118619886) (lf 882794047180668942)) (node (node (lf 1053944578930204810) (lf 9224317882944665042980) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 14564368585) (lf 3277139) (lf 108862456250418)) (node (node (lf 67623924949019) (lf 1126035154961088562) (lf 67623924949019) (lf 67623924949019)) (lf 1827033) (lf 7822122127965194256400) (lf 738668406630416398))) (node (node (node (lf 112709673787531) (lf 7231817313704694988822) (lf 112709673787531) (lf 112709673787531)) (lf 8043708269824413548682) (lf 1684415537923154006) (lf 981886979388424232)) (node (node (lf 1286173) (lf 9002893898167406329882) (lf 1286173) (lf 1286173)) (lf 48933972369477) (lf 3514795) (lf 115459526115348)) (node (node (lf 1958065) (lf 8781532978078582079530) (lf 1958065) (lf 1958065)) (lf 122610245066955) (lf 3285391) (lf 1126008769299300422)) (node (node (lf 8389107765) (lf 9003083072441500418116) (lf 8389107765) (lf 8389107765)) (lf 16712081609) (lf 6862891440528599253016) (lf 7231889366900686536718))) (node (node (node (lf 13892837519) (lf 8781415873493153955862) (lf 13892837519) (lf 13892837519)) (lf 13758931085) (lf 69827377979483) (lf 9298077849736501100602)) (node (node (lf 52228882915351) (lf 9002776810074652622884) (lf 52228882915351) (lf 52228882915351)) (lf 990910679573217476) (lf 3195179) (lf 738675003700289562)) (node (node (lf 1482805) (lf 9002956957358282653738) (lf 1482805) (lf 1482805)) (lf 8389369947) (lf 3219847) (lf 7231799293808627335180)) (node (lf 96718788214909369626001440) (lf 16175161517) (lf 9297870667660967264284) (lf 1098960780235292692)))) (node (node (node (node (lf 188431) (lf 891806189405683732) (lf 188431) (lf 188431)) (lf 954875284410613892) (lf 1974511) (lf 8043699236229295472668)) (node (node (lf 2080579607) (lf 9224281846451064619030) (lf 2080579607) (lf 2080579607)) (lf 8781650092016033906830) (lf 14020102025498824769596) (lf 891801246301208588)) (node (node (lf 3020234789) (lf 8781541981979301953572) (lf 3020234789) (lf 3020234789)) (lf 9076798002144061571222) (lf 3211591) (lf 945846092506480676)) (node (node (lf 3825541145) (lf 1126008766681628722) (lf 3825541145) (lf 3825541145)) (lf 14967070927) (lf 927848736225869854) (lf 9076680866765797359628))) (node (node (node (lf 13624270987) (lf 1107993268392067092) (lf 13624270987) (lf 13624270987)) (lf 14564270277) (lf 68727329169461) (lf 7822257243650597011486)) (node (node (lf 50031738724379) (lf 7453250302382673575962) (lf 50031738724379) (lf 50031738724379)) (lf 185823505580115) (lf 1056895) (lf 1098966829294845966)) (node (node (lf 95119232770189) (lf 9224471005331995918372) (lf 95119232770189) (lf 95119232770189)) (lf 16711884953) (lf 3539285) (lf 134151224066098)) (node (node (lf 138001394393243) (lf 9002902928456405270596) (lf 138001394393243) (lf 138001394393243)) (lf 1810641) (lf 6862900443329807499280) (lf 6051225688587089690638))) (node (node (node (lf 112711552835717) (lf 7305649325995941199894) (lf 112711552835717) (lf 112711552835717)) (lf 1679437) (lf 17114800375) (lf 8043618180232095678508)) (node (node (lf 33537051025421) (lf 7748524308352129875994) (lf 33537051025421) (lf 33537051025421)) (lf 64327135158293) (lf 3293453) (lf 725164212468531222)) (node (node (lf 1958031) (lf 7453376411968333201450) (lf 1958031) (lf 1958031)) (lf 138003407855819) (lf 3457393) (lf 1107996569813041226)) (node (node (lf 12685107381) (lf 9224471022924181962820) (lf 12685107381) (lf 12685107381)) (lf 2031816) (lf 8043492068447412797464) (lf 7453367389375915655182))) (node (node (node (lf 10035389090458612408332) (lf 882787994900512790) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 43435743043599) (lf 1702429936701104186) (lf 8855419042361449857082)) (node (node (lf 86441664369572614550765582) (lf 891802890870865956) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1098999269854716100) (lf 3326251) (lf 88521021210650)) (node (node (lf 64324987412501) (lf 9076870034442821681194) (lf 64324987412501) (lf 64324987412501)) (lf 6241755165) (lf 3342715) (lf 6272631652368769122316)) (node (lf 1515681) (lf 16980517037) (lf 7822194192156302082076) (lf 882790193923571732))))) (node (node (node (node (node (lf 1597573) (lf 90163309215764) (lf 1597573) (lf 1597573)) (lf 1663171) (lf 131957100478636) (lf 7600869292068403839004)) (node (node (lf 10403111059) (lf 1107967979624480790) (lf 10403111059) (lf 10403111059)) (lf 122609439695047) (lf 138005018534075) (lf 9298140911126400680014)) (node (node (lf 999887088878010510) (lf 1107975676205875236) (lf 999887088878010510) (lf 999887088878010510)) (lf 65426780905495) (lf 3309875) (lf 1157540563290570778)) (node (node (lf 1098981675520925860) (lf 909834881834975282) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14832853149) (lf 3473789) (lf 9224110704167666089996))) (node (node (node (lf 10201727108) (lf 1125993373518610452) (lf 10201727108) (lf 10201727108)) (lf 963883583378350274) (lf 16443662547) (lf 9150566931048665137180)) (node (node (lf 118207768879251) (lf 738675004639838234) (lf 118207768879251) (lf 118207768879251)) (lf 14027448521) (lf 16980353213) (lf 1125988426924900364)) (node (node (lf 98967590576260) (lf 8781559996377811468324) (lf 98967590576260) (lf 98967590576260)) (lf 8120901717) (lf 3260747) (lf 882798996258062378)) (node (node (lf 16711622837) (lf 1126010965704917042) (lf 16711622837) (lf 16711622837)) (lf 14967038111) (lf 981901280086278228) (lf 9002902897670079692812))) (node (node (node (lf 24740957921293) (lf 1107994367903711252) (lf 24740957921293) (lf 24740957921293)) (lf 1486237360290627659) (lf 139104664330421) (lf 9371783745845017919518)) (node (node (lf 120407060603027) (lf 1071941381091901466) (lf 120407060603027) (lf 120407060603027)) (lf 120410953375891) (lf 2105597) (lf 93469293232148)) (node (node (lf 11879686309) (lf 945849385739501610) (lf 11879686309) (lf 11879686309)) (lf 67626072694859) (lf 3440993) (lf 1071964474259128388)) (node (node (lf 1126003273486385306) (lf 9002920942854914785348) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 9445732885817342951584) (lf 7527109330774125920272) (lf 7305649321597894688782))) (node (node (node (lf 7527046286980775231620) (lf 9076536757075279380502) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 14027432139) (lf 13872528070710125068344) (lf 8043618184630142189620)) (node (node (lf 121506572230797) (lf 9076897047244492931098) (lf 121506572230797) (lf 121506572230797)) (lf 134704738771155) (lf 3522841) (lf 891801246972297238)) (node (node (lf 1450157) (lf 9224263843047671382058) (lf 1450157) (lf 1450157)) (lf 8191345281055680184474) (lf 3252619) (lf 1108019659557224564)) (node (node (lf 16980091061) (lf 9002956972751445442630) (lf 16980091061) (lf 16980091061)) (lf 16846282987) (lf 6641539521041959993372) (lf 9224254820455253835790)))) (node (node (node (node (lf 106662426919044) (lf 945846087204503572) (lf 106662426919044) (lf 106662426919044)) (lf 5704884293) (lf 201218144985166) (lf 7822257242551085383708)) (node (node (lf 29139004497941) (lf 7748515298953851863062) (lf 29139004497941) (lf 29139004497941)) (lf 131405532717199) (lf 9372081034554964132026) (lf 725162012774154252)) (node (node (lf 270361) (lf 7748515306650433257508) (lf 270361) (lf 270361)) (lf 119311441649815) (lf 3408193) (lf 1125988427864424474)) (node (node (lf 1098981675520925860) (lf 1107993268392067122) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14832738461) (lf 3408255) (lf 891789696731332620))) (node (node (node (lf 13423018128) (lf 115454224252948) (lf 13423018128) (lf 13423018128)) (lf 1646665) (lf 1126035163149394130) (lf 6862963501421172195358)) (node (node (lf 84628054252200188107210772) (lf 7748371185964799000602) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16174948557) (lf 115457138711704186634616894) (lf 738678859104550926)) (node (node (lf 19998916651) (lf 8781596025174830497828) (lf 19998916651) (lf 19998916651)) (lf 14564384969) (lf 3162451) (lf 1098971778372239402)) (node (node (lf 34638576115755) (lf 1099009158747635762) (lf 34638576115755) (lf 34638576115755)) (lf 778321) (lf 5829873768000938803216) (lf 8781596011980690964492))) (node (node (node (lf 1207006483456327693) (lf 1098993765584617492) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 120410416455883) (lf 1135041812513849524) (lf 9298140884738121613342)) (node (node (lf 8043618172539944263826) (lf 7453367395972985421850) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 8929206032956583854226) (lf 3350935) (lf 108856349040660)) (node (node (lf 6936768500368374268044) (lf 7305793452179133595690) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 121510733439179) (lf 3539297) (lf 945864784204152902)) (node (node (lf 4094124061) (lf 9002956971651933814852) (lf 4094124061) (lf 4094124061)) (lf 958533) (lf 9371873810140984098832) (lf 9002749776382260445198))) (node (node (node (lf 5301854223) (lf 7305676347593705472022) (lf 5301854223) (lf 5301854223)) (lf 14832738507) (lf 16712114361) (lf 8043735278220454035508)) (node (node (lf 990895282853224602) (lf 7453250307880231714852) (lf 990895282853224602) (lf 990895282853224602)) (lf 134704738771141) (lf 3490077) (lf 1098966829831716886)) (node (node (lf 20535738419) (lf 9076707904856236048426) (lf 20535738419) (lf 20535738419)) (lf 9224371956382669815962) (lf 3473785) (lf 945832893064839180)) (node (node (lf 4228341791) (lf 9224480031222948347974) (lf 4228341791) (lf 4228341791)) (lf 16846250155) (lf 8043492070646436053020) (lf 882787994900283412)))) (node (node (node (node (lf 11074117765) (lf 1125990074983677972) (lf 11074117765) (lf 11074117765)) (lf 954875284611965122) (lf 1974385) (lf 9150422815860589019164)) (node (node (lf 1243022086335823893) (lf 9002902903167637831702) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 8781587041621250719886) (lf 14020102025499227619420) (lf 765700456734605324)) (node (node (lf 1319065) (lf 9224254832549881741348) (lf 1319065) (lf 1319065)) (lf 135804116164759) (lf 3522881) (lf 1157532867380150308)) (node (node (lf 16510288022) (lf 1071965570347876402) (lf 16510288022) (lf 16510288022)) (lf 6375989279) (lf 927848736091652124) (lf 7453367388276404027404))) (node (node (node (lf 13624254603) (lf 909834881834975252) (lf 13624254603) (lf 13624254603)) (lf 13490512069) (lf 8121131061) (lf 7822230222052832739358)) (node (node (lf 1269787) (lf 9224110711864247484442) (lf 1269787) (lf 1269787)) (lf 1728595) (lf 1153061709118619870) (lf 891801246435426318)) (node (node (lf 1417261) (lf 9003083054849314373668) (lf 1417261) (lf 1417261)) (lf 16711885013) (lf 3293523) (lf 111061479538738)) (node (node (lf 67623924883483) (lf 7453376426261984362564) (lf 67623924883483) (lf 67623924883483)) (lf 1827025) (lf 8043483056850111528976) (lf 882783596853755918))) (node (node (node (lf 112711552835723) (lf 6272631657866327261206) (lf 112711552835723) (lf 112711552835723)) (lf 8634004080183119200394) (lf 205616728432726) (lf 7822230229749414133804)) (node (node (lf 15944730714125) (lf 9076680874462378754074) (lf 15944730714125) (lf 15944730714125)) (lf 51132995625029) (lf 3547567) (lf 134151224066068)) (node (node (lf 1400975) (lf 9002893906963499352106) (lf 1400975) (lf 1400975)) (lf 138003676356811) (lf 3309935) (lf 945866983227408458)) (node (node (lf 4094009373) (lf 9076870048736472842308) (lf 4094009373) (lf 4094009373)) (lf 16644964552) (lf 7526974227183351070744) (lf 7305676343195658960910))) (node (node (node (lf 927828394321764490) (lf 9002776802378071228438) (lf 927828394321764490) (lf 927828394321764490)) (lf 8117504253868195217548) (lf 69827377979451) (lf 8043708259921224646714)) (node (node (lf 52228882915343) (lf 9076563786369625047076) (lf 52228882915343) (lf 52228882915343)) (lf 1098999269854716114) (lf 3244331) (lf 738678859909857306)) (node (node (lf 31339638579221) (lf 9076743933653255077930) (lf 31339638579221) (lf 31339638579221)) (lf 6241869853) (lf 3244411) (lf 7305586270103599759372)) (node (lf 1548473) (lf 16980467917) (lf 9371657643955939688476) (lf 738675003700232212)))) (node (node (node (node (lf 581647) (lf 909820588183601172) (lf 581647) (lf 581647)) (lf 1630279) (lf 1974481) (lf 8043708243428550230044)) (node (node (lf 47830836387863) (lf 9224317875248083648534) (lf 47830836387863) (lf 47830836387863)) (lf 5436465229) (lf 16980599029) (lf 909815644810723340)) (node (node (lf 3557138469) (lf 9002902910864219226148) (lf 3557138469) (lf 3557138469)) (lf 9076770979996205891734) (lf 3260743) (lf 1098968479837356068)) (node (node (lf 8120639513) (lf 945866977925742642) (lf 8120639513) (lf 8120639513)) (lf 17114587355) (lf 981891931754414110) (lf 9224254819355742208012))) (node (node (node (lf 11476885643) (lf 909835981346619412) (lf 11476885643) (lf 11476885643)) (lf 1646789) (lf 136905641320629) (lf 8043618172535514284062)) (node (node (lf 50031738740763) (lf 8781415875692177211418) (lf 50031738740763) (lf 50031738740763)) (lf 185823505596499) (lf 1056893) (lf 1125988427059118094)) (node (node (lf 11611234469) (lf 9224480012531250675748) (lf 11611234469) (lf 11611234469)) (lf 1794139) (lf 3359063) (lf 137449758998578)) (node (node (lf 138001260044443) (lf 9076689904751377694788) (lf 138001260044443) (lf 138001260044443)) (lf 1810593) (lf 7526983229984559317008) (lf 7231817309306648477710))) (node (node (node (lf 6346382602072256233604) (lf 7453223278585886048278) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 44535388921925) (lf 16712130775) (lf 8043708252224643252268)) (node (node (lf 51129237069837) (lf 8781541976481743814682) (lf 51129237069837) (lf 51129237069837)) (lf 64327135043605) (lf 3490065) (lf 738678859641421846)) (node (node (lf 130853696258190) (lf 7748524317148222898218) (lf 130853696258190) (lf 130853696258190)) (lf 120410684874907) (lf 3482023) (lf 1126010968322555978)) (node (node (lf 12685107373) (lf 9224480030123436720196) (lf 12685107373) (lf 12685107373)) (lf 1958123) (lf 7527046284777389129752) (lf 7748515294555805351950))) (node (node (node (lf 9731956877) (lf 891795194289471510) (lf 9731956877) (lf 9731956877)) (lf 61028197556239) (lf 1702428837122097210) (lf 9150566947541339553850)) (node (node (lf 87421577519247) (lf 909817289648783396) (lf 87421577519247) (lf 87421577519247)) (lf 1761367) (lf 3457325) (lf 882794047985975322)) (node (node (lf 64324987297813) (lf 9076897056040585953322) (lf 64324987297813) (lf 64324987297813)) (lf 8389369885) (lf 3375485) (lf 7305649320498383061004)) (node (lf 1450145) (lf 16174915757) (lf 8043555121041219354652) (lf 909811792090447892))))) (node (node (node (node (node (lf 1204363) (lf 882795691481792532) (lf 1204363) (lf 1204363)) (lf 1728707) (lf 138554170245292) (lf 7822230220953321111580)) (node (node (lf 14161207443) (lf 1125982378402398230) (lf 14161207443) (lf 14161207443)) (lf 131405532717255) (lf 138004481663163) (lf 9371927887421373104206)) (node (node (lf 1318945) (lf 1125990074983792676) (lf 1318945) (lf 1318945)) (lf 103367511432038939215052822) (lf 3326259) (lf 1071945232335880218)) (node (node (lf 134153036562613) (lf 945863679390810162) (lf 134153036562613) (lf 134153036562613)) (lf 14832804045) (lf 3506557) (lf 7305676342096147333132))) (node (node (node (lf 109961364504708) (lf 107756703334420) (lf 109961364504708) (lf 109961364504708)) (lf 113263121064130) (lf 16846348531) (lf 9298140883638609985564)) (node (node (lf 14429659287) (lf 7231862351899992031258) (lf 14429659287) (lf 14429659287)) (lf 16174948559) (lf 9445872513900345000124) (lf 88520215658510)) (node (node (lf 1333096279248805924) (lf 9002920925262728740900) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 5973385241) (lf 3293515) (lf 891806195512819754)) (node (node (lf 1531963) (lf 1071972167417741362) (lf 1531963) (lf 1531963)) (lf 17114587343) (lf 5756068777307456864272) (lf 9076689873965052117004))) (node (node (node (lf 42333143965709) (lf 1126008766681628692) (lf 42333143965709) (lf 42333143965709)) (lf 181424653697099) (lf 1135043461982863572) (lf 8043699237328807100446)) (node (node (lf 120407060603019) (lf 1098962979258777626) (lf 120407060603019) (lf 120407060603019)) (lf 133605361344659) (lf 2105593) (lf 141298653020180)) (node (node (lf 11879686285) (lf 1071950177184923690) (lf 11879686285) (lf 11879686285)) (lf 50033349713947) (lf 3473761) (lf 1098986072023400516)) (node (node (lf 137451504222362) (lf 9076707919149887209540) (lf 137451504222362) (lf 137451504222362)) (lf 1990891) (lf 7822257235954015617040) (lf 7453223274187839537166))) (node (node (node (lf 7527046286980976582788) (lf 9224110709665224228886) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 121509793849541) (lf 16712130805) (lf 9371783757939645825076)) (node (node (lf 121508719730843) (lf 765702099962249252) (lf 121508719730843) (lf 121508719730843)) (lf 121510330785989) (lf 3244315) (lf 909815645481811990)) (node (node (lf 1450129) (lf 7748542331546732412970) (lf 1450129) (lf 1450129)) (lf 9224371956933029675162) (lf 3408249) (lf 1126034058066739316)) (node (node (lf 12684992669) (lf 9224317901636362715206) (lf 12684992669) (lf 12684992669)) (lf 16040943819) (lf 6862900449926877265948) (lf 738672804676943892)))) (node (node (node (node (lf 1155205) (lf 1071946878649925652) (lf 1155205) (lf 1155205)) (lf 1459212463857270853) (lf 201219084509262) (lf 7896044218846057807900)) (node (node (lf 46731190542357) (lf 9002893895968383074326) (lf 46731190542357) (lf 46731190542357)) (lf 122609439662223) (lf 9298289549712696230074) (lf 725164211797442572)) (node (node (lf 270353) (lf 8781532974780047196196) (lf 270353) (lf 270353)) (lf 122609976631447) (lf 3440961) (lf 765702107411333156)) (node (node (lf 1515671) (lf 1126007667169984562) (lf 1515671) (lf 1515671)) (lf 16980353181) (lf 3473791) (lf 945832893065084940))) (node (node (node (lf 9597722763) (lf 134148203626516) (lf 9597722763) (lf 9597722763)) (lf 114912455614661) (lf 2007157) (lf 7527046288075924013086)) (node (node (lf 10330573028833030774804) (lf 8781388854094412939290) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 14027432081) (lf 140204578889967) (lf 765700456868823054)) (node (node (lf 12550774955) (lf 9002956954059747770404) (lf 12550774955) (lf 12550774955)) (lf 16711885015) (lf 3195219) (lf 1125993376136511530)) (node (node (lf 32439015923739) (lf 1108019656671526962) (lf 32439015923739) (lf 32439015923739)) (lf 106390194915959185433296928) (lf 6862891436130552741904) (lf 9002956940865608237068))) (node (node (node (lf 1207006484530069517) (lf 1108000964973576212) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 129207314784459) (lf 1135043461982617780) (lf 9371927861033094037534)) (node (node (lf 8043618172539944263818) (lf 7748515301152875118618) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 8929206034056095482002) (lf 3449251) (lf 108862456250388)) (node (node (lf 1450155) (lf 7453367404769078444074) (lf 1450155) (lf 1450155)) (lf 121510733373595) (lf 3211631) (lf 1071965573770756166)) (node (node (lf 8389107771) (lf 9076743947946906239044) (lf 8389107771) (lf 8389107771)) (lf 958501) (lf 5829873772398985314328) (lf 9076536752677232869390))) (node (node (node (lf 9731956875) (lf 7453250300183650320406) (lf 9731956875) (lf 9731956875)) (lf 13758980237) (lf 9445854497302812229816) (lf 7822338323837052616762)) (node (node (lf 990895282853224588) (lf 7748398213060121411620) (lf 990895282853224588) (lf 990895282853224588)) (lf 134705007206597) (lf 3359007) (lf 1107974029086474262)) (node (node (lf 168229171789875) (lf 9224281857446180896810) (lf 168229171789875) (lf 168229171789875)) (lf 6241869909) (lf 3506553) (lf 6051207673089068548108)) (node (node (lf 8523341883) (lf 9224317903835385970762) (lf 8523341883) (lf 8523341883)) (lf 15772246187) (lf 8855148809891132719132) (lf 909809593067159572)))) (node (node (node (node (lf 13221601413) (lf 93461844148244) (lf 13221601413) (lf 13221601413)) (lf 918844288368394372) (lf 13577380161132323012656) (lf 9297996768450533867548)) (node (node (lf 1243039680132481045) (lf 9224263832052555104278) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 8781650092566125297806) (lf 14020102025499227619388) (lf 88520081686540)) (node (node (lf 1319057) (lf 7453376408669798318116) (lf 1319057) (lf 1319057)) (lf 135804653068487) (lf 3547567) (lf 891802896977936420)) (node (node (lf 3825639449) (lf 1098987168514752562) (lf 3825639449) (lf 3825639449)) (lf 8523603999) (lf 981891931620196380) (lf 8781532961585907662860))) (node (node (node (lf 10403045515) (lf 1071964470836232212) (lf 10403045515) (lf 10403045515)) (lf 14564270279) (lf 8389566549) (lf 8043591150937750011934)) (node (node (lf 32437673631771) (lf 7231889373497756303386) (lf 32437673631771) (lf 32437673631771)) (lf 1522266157846528083) (lf 1153061709118554334) (lf 909815644944941070)) (node (node (lf 24741897609229) (lf 9224443983734231646244) (lf 24741897609229) (lf 24741897609229)) (lf 14564368537) (lf 3342675) (lf 115459526115378)) (node (node (lf 103916399583387) (lf 7748524331441874059332) (lf 103916399583387) (lf 103916399583387)) (lf 1826977) (lf 9371648630159615164432) (lf 6051207674188580175886))) (node (node (node (lf 95118293049477) (lf 738672805616582678) (lf 95118293049477) (lf 95118293049477)) (lf 8634058123378647646346) (lf 205617131085910) (lf 9371756731943835041836)) (node (node (lf 33537051025429) (lf 9224254827052323602458) (lf 33537051025429) (lf 33537051025429)) (lf 64327135158341) (lf 3178765) (lf 135250735710228)) (node (node (lf 1958059) (lf 9076680883258471776298) (lf 1958059) (lf 1958059)) (lf 122610245001371) (lf 3342703) (lf 1071967772794011722)) (node (node (lf 8389107757) (lf 9224444001326417690692) (lf 8389107757) (lf 8389107757)) (lf 2031856) (lf 8043483061248158040088) (lf 882783596854001678))) (node (node (node (lf 82209907429036952849072140) (lf 9076563778673043652630) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1695823) (lf 68727731871803) (lf 9371873833230728282170)) (node (node (lf 52231030431771) (lf 9224137738959569895460) (lf 52231030431771) (lf 52231030431771)) (lf 1098997070630109380) (lf 3260715) (lf 738675009941438490)) (node (node (lf 29140480991253) (lf 9224317886243199926314) (lf 29140480991253) (lf 29140480991253)) (lf 6241820749) (lf 3277179) (lf 7453160222693544607756)) (node (lf 1548449) (lf 15772262573) (lf 6641602571436743295004) (lf 765696601867108372)))) (node (node (node (node (lf 581655) (lf 1071950177184858132) (lf 581655) (lf 581655)) (lf 5839118407) (lf 1974449) (lf 9371873816738053865500)) (node (node (lf 5838675991) (lf 9003083047152732979222) (lf 5838675991) (lf 5838675991)) (lf 5436448785) (lf 139105067245757) (lf 945844441829752844)) (node (node (lf 12081004709) (lf 9076689887159191650340) (lf 12081004709) (lf 12081004709)) (lf 9076798002144061472918) (lf 3162443) (lf 1125990077601628196)) (node (node (lf 1515701) (lf 1071967769371164722) (lf 1515701) (lf 1515701)) (lf 14967070879) (lf 927848737702264884) (lf 7453376395475658784780))) (node (node (node (lf 13624369291) (lf 945864778902454292) (lf 13624369291) (lf 13624369291)) (lf 1712329) (lf 139104933028053) (lf 8855274911780210950174)) (node (node (lf 1270064574955225115) (lf 882790193923768346) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 120410953392339) (lf 1056889) (lf 88520752545812)) (node (node (lf 103915460059277) (lf 882798990016790570) (lf 103915460059277) (lf 103915460059277)) (lf 67626206978131) (lf 3318163) (lf 891820489163980868)) (node (node (lf 103366643761306) (lf 9224263857341322543172) (lf 103366643761306) (lf 103366643761306)) (lf 1777873) (lf 8043492064049366286352) (lf 6272631653468280750094))) (node (node (node (lf 7526974222789667537028) (lf 7748371183765775745046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 42336231399437) (lf 140204310421719) (lf 9298140892434703007788)) (node (node (lf 51131384569883) (lf 9002902905366661087258) (lf 51131384569883) (lf 51131384569883)) (lf 102762974726248130400632852) (lf 3293461) (lf 765700457405693974)) (node (node (lf 3288702993) (lf 8781541985277836836906) (lf 3288702993) (lf 3288702993)) (lf 138003407855771) (lf 3506545) (lf 1098993768604794962)) (node (node (lf 12685107357) (lf 7748542346939895201862) (lf 12685107357) (lf 12685107357)) (lf 2056427) (lf 6862999526919656341528) (lf 8781532962685419290638))) (node (node (node (lf 14026940559) (lf 909809593067388950) (lf 14026940559) (lf 14026940559)) (lf 61028197523471) (lf 1702429936633724986) (lf 9298140900131284402234)) (node (node (lf 122606218076303) (lf 945846087204618276) (lf 122606218076303) (lf 122606218076303)) (lf 65426781003847) (lf 3195187) (lf 891801247240732698)) (node (node (lf 93091568025198314593337364) (lf 9224471008630530801706) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832853205) (lf 3391869) (lf 7748371178268217606156)) (node (lf 1153024871049330848) (lf 16980222125) (lf 9297933718055750565916) (lf 1071941381091704852))))))
set_option maxRecDepth 524288 in
private def p19027 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b1e0d1846e958b04ac561c50302dd2b0619e825b04912afe1758292957b0bac165800305252aee21582ce9573007c42c4ab784962ad650b82ba9567032c08980e507892ac616d82b894e70d1c5394aaf942e092a556c4cd02512aae1178226955308cc10a4aa78466089a552c013145d2a8e13c8220954308cc1144a9f834e28ea54ec57f0ab1086e00c853513ea0d1c10d4a9995322a6e0dd81fe9533108c1f2848f093e07fa0c0c18102452a5e24083ca83d70e3c0f580ee84e309c41494a9585fe0c0c42d4a9384960bf413b822a94ff0d1c113822904ee0bf4539c24b142e14fa50cc347143214fa537c2db02f6291a536c347035e280a530c1af02de04ac0b98a41826a049251fc203019d27f600c82928b0300dc042800c8ad7091c116825b042d157611a80268aa70d1c0d785458496150e0b885070a5114fe1a382bc8a1712f451f44ad807e29fa232c4bd14d9074e25f81d2821712fc23240e18216038224bc4bb0959106625e849680f7043c03d410d89821062057c10d015d02b608680ac893712f424d4495897a125224cc4bd0931141e285850689d714fc27544df8a7e137a26dc53f09b513f62ae84fc8a7315ac29c452b8b0214aa274c55309d10ebe2a283ae8a83150c1d745138a820eba0f9c51303e5144628881f2821308044fe40f9821203e203cc10f00f103ee08480fa80af015c53944c3898629ba518c01714c1086600c821884a708141294077821e01da263c4c1148113161008a308277005409d42178402085a041c117010503ae08980ea81d3044c0744255840a0952082c1110209040608881008597081c16542c9840e0b2210ac201042908a61018228844f080c11342cd840e0b32167c207059d0946102825084b3081412c40b3822a02ca12bc20504ad12e626184b888df131c23741038222040a25bc4c3096d12d626184b48967130c25944b1898612c2253c4c5094d2a260198a888ad308042b44331822a0cc228dc0410a3515360b88503025514560f983af0a9a145228bc1f30a2e1452548c171143b04b4281ca1d0a052a3e07e807480c300bc03e80609477021407e8a3a8437080412482bb04b60b4410d4a8d85fe0ed61a2829b8496285c15e429585360ed414a4a8b840e0f2a2adc201019d151e15083af0a8e15742ad8a408af30fb421583ca8a4f11fc2bc852695130f8c0a18132950f069c5014a53801e294a542c34905752a0e10283ca95030d2415e4a7f86ba09622bbc5530aed29f6044836294f712a423f4a798696092a53bc137025529d623f8a0d057913ee27d847f0a1615ea2b9c4a9081d153e2b9854e8ce711cc23c86728cbf196c23a865e93ef27dc0954a7383ce03ba538c40d048e27d42aa4a6f873a12e2155c2ab07020f1220bc4c1082d03be08980ee94db076424c4a6b884e287a2b4c0130ad10cc605381a1066129a619683a1054a0f12071c10f008e0dec0714a678216075402280e294cb05e40be882884a700d41294331866202ca531c23d07a92986135803500bd152e0448a5089bb152c26e407782c60a8403b4a5f862602aa322c203002608d410b46298b0e13b62a584ec8c0310841e545f58c0218a430c80bd0be91806300864501721a0252ec425141f080c1e5464f941e1062300c0bb016e193a2e0c1b5025516de30085b700961702300c04700921802246c3df0919296e009800c94b30f841e54a578082003252ac039001913c62ae84f094a70214528c031001913862b584e0949f003c006450f8a1e07ca526c3dd0825138e2a584e28b1700ec00641d38866074a277c58b09dd292e22b8a4989fe158e2b98562948f0ae44ff816c948b0d1451e4a43875e11942a485448ad308f410b44cf83e6143c267856908c91346268855a8993132426383d69483058c150841883a7074c24d4a3f83b20df4232849b0ace15fe2c0857e89cb10941e544d589aa139251ec1b1140528ee01b80d0947303f40654a37825a13d42984a35811217fe01b800c8bf30d1415d41d783ae073c0e585fe83af17e40eb86168457080c11540ed822603b2519c11303be07fa067c423079503360678007019908c610082a5073628c411883c5049a0ccc10d4a3186fe0e0410d450d8a1a07ca118c2a504620f12517c20104310a4e100821a846308c41494a2d80620172515c1b102e1153626a854c8a93133c2b444d389a615241d745898b161622514c24d06c9289e4998347125514262c085088acb14c4273c56509cd1c5638a871303fd28960d9893e8e430f7c203469387be1012348c6930d2207fa38fc71f0e4207fa511c427079528861f683ca943f0f7c1e54a1d8aa613da363c6c50d8e07fa50dc201079528661248a178a4614c250ac4eb0af314fc2bc4a1387de0f2a28dc20507de0962265c51b099614841234a1187ca0f2a112c2030449283e0f9855b0aba1442506c5310aeb15942ba413b806604ec02e453d8b1614f24fbc9f7049127f601789fc899b133427d4a0b849628264fb812c8a471594291452d840a005c135821a8a3314642964a0781aa0302502c16f13fe0aea29ac53f0a6914ce2a9853294070af4500c17113ff14d429f850493fb005c006457182f205ba26bc57109ad27ee2a9850293f327d412549f789f227d629f85268a3315c428c49f3801e00bc00649f18ae6146a27ac56509e9) (ReplayFast.packedGroup 6 0x1c1437d8709022204540ca80ab05fa124653786c088eb044408980cd01b22dfc384826908230f3437e418587be123c24883df152d03c6247848d084e104206cc1110226033427186f902aa055c0888113019a1aac1db80d9096a1c2c27186f915121a3c386811707861c1c25481850ae615544fa80f10e020a5c12385cd008e187a0c2c27704fa146c38040f18222044c06684e30df20f8c02080f081b3044408980cd09c61be40ab81110226033427186f907c60edc38384b701b211d45c78133027a172c3808205170e044408980cd0dfa1bd41f183c103f607dc1de81fd0c020f2c38484290e0a0bc437d818505ae05e433645cb8222044c06684e30df20f8c38383b7096e036423a8b8f026604f437a83c304860a441018601079e1c2223ac1110226033427186f915121a3c38681170a361c0423a827d0d5600e403a4475822e044c2e586870cea187423a8045008e1a1432e83ff0d0503c6099813d0dea2e1c07840d98222044c066870d01b2138c37c83e30c021c2459585148aaf007c37f4515879e1bd2271c111022603343868b090df5103e2ab840e81b307ec0fb81fd040a081c06c44578952115a0f9c3e1006a09bc12b40f7830605dc30140f5808a182a079c06b0d5503c61e886fc81bb09f457840d98e0a0d1438040ad87d60f2a03bc0f30542058c28a81f301b2037426e84e300ee03c405640f382c603dc07a80f303e61374271864a88b71684088863d022607c422d85f489c3066c0b081f309c21374320445b87820edc22d8b39158d2e46217810a8c83035403d44e182c2138405744778222044c05e80bb08ee17ca30ac1110226190405c86148c2f044408986168bb3044408981150ba602e42ec464b80ee035405646258c4a02dc325464d816e0df432645db8222044c08a85db016e175a321c111022611e423a8b0a88e7044408984730c2f185c32146738222044c3398b10971f0edc1e1803900820a5a5c6c23314fd2ac617f8ab0971706cc1a58a790952149a19dc3db03420cea265c279145e0a4c116825b09962a8a5a8cb5103fd2e265c4881105b224425c4c2d705b6201a59cc4b5163a12e2177c3ef16710bb617682ef03fd2e1e1348256970b07840c14b83884e0f7c2484b8184ae0a8c12c4b7f87be108c24e848e96fb081c2724a398006000451c4b23840a0224256835d15770f1c1674271802e09c2350c2a308561a842158abb16460b325bdc2d9057508661008218941b0aec506847c87372c6c1cd82569443108c5104b7984660f625bbc00300bd2dd60d38a0496e7045c089801500bd2d7e5af873e96e30c0c5014b6f85fa02aa5b6c73b079a1cc25b5c3cd07a21c725b4c3d10d592d9e1e686e296cb0f041de82f504292d8e08b811100e92d8608b8111051201d25afc3d10e2d2d761e8871896b70f443874b5982ee05ba52fc111022a021c52f4b5788ce11225aac42907952d4e1e8871a96931b74287c3d10dc51386270850e81f30e5c0f880f88b470f4436e459b88ce0f6a154c2a9169110f600a814902490ebe11c822686430f5c0d2843d030d0c7619083b306390dde14f8377075d16562cd85a3017216521eac44307a92d46199832b04512d3e01d828904a92d3600884c982462bec0cf84c8969704f40904b4982ce01c40414b4787de2ce428d8b45844e08ac155c39905552d0e09e8406956f0d1455b438d871a03ba5a0c01116792cfe1c381fe967b04840f08122967700040904b398082095259bc345057910461d38410966b0bfc5394b3186b62aea1c7cb31071e0332155c32d05552cce13e824a966300f41f681bd091a04cc06681e9151203ba597c141037306e40994aff87de2bfa596c6dd1657045c08a801100492ca60e080c8964f1cc4592c3d10e212c8e19583a103fd2c861ad825681db00bc03e800f00c2017c0f380ec963f11745634b1d87ca033a58dc26915c10cee19d80b295670d6c2158257000e0b32350c381070e0b32264c4c90d412a662648a98953713245594a6989922a6a155c4c9055528ce2648a688463132411843c5899228ca0ffc4c90789062e26481fe8313062c0fa818896330bfc1104b178a6a0aea585cb0b0c99185e05c8616962b0bf45374b13884e2882588c61b0c8e02dc338463181120d7c065462d8bc618c405d862c961f0fb40de81328a97003c2a54b0d836a04b2547c037151d2c2e33f80b70c4d2c260d88a90960f0d2c0da8a0a80c3003c0304b05868e0aea581c4a914e92c0601f835d04ad2bfe020813295fb00d4135825495f700440904af98026085a229c4a908a52826504824695ef050c13a4af5837a2a22579c3dd07952bc6556824689f713ec0964aef8aee13da541c3e115052bb61f183ca95d715fc2a04ae993f213e2573c3df019d2b961f0803504de0952571c1b10a992b861f08254821b157c0864411882212e256fc019042d2b76215835f01120b3256dc279048d2b66091819f03292b5e1d3829095ab021c4404ad3948204aa568c1db037d152e103854a946b081c51a46a183c205940ff469f8d421a7c0ff47058e0a1c0c0ff4acd959a04a2567c31901550cde19b80b28a9315240854acd826a0482565c2d10575086e00c821b14c313e42828a60955b2ab42944aa5835e2a422abc4cd0aad019e11e8aa480c7019c00080629593123c261c4c30915)) (q (ReplayFast.packedGroup 6 0x3642178107068202bc305829f148502be06683410222044c04685e70726045c2d785d900f6185419484bf01b210bc08380af0ace15bc2bf84d30542184c1fc83fd0c2e075c24d40af819a176403d8615033a0ca45c880d8811b03342ec807b0c2a067419484bf022e044408380b906ea16ec0468617015e0d2c1a180e30c720fe42a3863e81c70a7c02385410a560982057c111022e16ec06c8b7f085e0334089810b0ada1344263863f07f20fec03186390c5a0124352408d819a176403d8615033a0ca406c842f0a1501ee06c8b7f019a0444089807b01c617640bf80b90b32086c2fa80af08e6023431d808f0db1023608884430c66023436c40af822203345bf80e302fe02e41ba85d9085e10fc220863b0c660c9c0478197015d05fe06680e30bb22dfc21781110226164c10d85f502fe10fc220860d0c060dbc1938197012202be36c834905be14ec26a80ae82ff044c08b85af022a185c2398373092a161426884c70756184a071cb7f085e033408b81110226045405d80bd0b5a164410d85f508f2038c2f981cf0832161426884c7075617ba071c111022a044c2e7843f088217ac2f280910db101ee06c8b7f019a0edc08b8111022601ec2ed83f101b6130407184b50bea07bc20885b502c6131c0bf85610ab215fc1f981cf0392066c3134411898203342ed842f022e044408380b7039a16fc0b184c70ac2156428b857f032e18dc22083ad0c9a126a1f9c42f020e044c20c85170c4e065c0cdc4410c1105fe0888113019a2dfc2cb821b0bea17b40f685db085e041c0d58643036610fc22086210c12065c048850d0a1205fa06dc1110226188c05b864880f701ec1f8867a80f7044408980cd01b22dfc2d0821b0bea12ec22d81170b9204542f08611020e058c15084c70abe158426e8653033601ec06d851687e3045c08a83ab87a600b210dc3b7031b12dc25a812787ba1802071c46701b307ec0fb83bd03fa036425380e3079e086c1d6843108720584093871f0756063433243ab819a06cc3884161819a124433e412781c607dc1de80d9094e086c1d684bd079e033408b8107022604541d586110bc2172422d81d90ca605840cd851109e2049a1d5c1110226033406c821b01c607dc1de84a7075a10dc1f885f50c860eaa1f8c1fb078211bc1db83bd096e11641ee83cb1436081c17885a4875707ec1e0846f08a207dc1de80d9094e086c1d684bd01c60f3406683b70222044c3a483f3003212dc1d585f4875b0334088811316150eae0f780cd0bb6045c0888107039e0fc405b864d08ca16fc2be8589092e0eac1d684e10c550fc606681170222044c2da85ed072e125c2c6858f0afe134424c84c706f2188c58883fd0241086e07183cd079e07dc1de80d9094e03341e083b703f6044408981fd043611dc05d80bd0e3e1d242f981cf06e610c424c85f10afa11bc2c4845107e612dc2fa839103de125a10dc0e3079a0f3c0fb83bd01b2129c06683c103f607f430b84310c2a11bc1f8871f0e92006410d83d302420ff456f421b83ee0ef425381fb078211bc10d856900320fdc090421b8402086a1f9c20107ba106c10dc3cb08061004214813d04d21cf43b0872f04361d721f8c0cd076e07ec088811303ee07f41a584730bea12dc22c83dd0836100c20083f10e3209a438a43f187860ef41e581491436081413a40e381b21d9c0fb83bd094e03341db81170222044c07183e107c60f743ac872d096e0d2c0da85f50c22172433f81d906fa126c2c284d1098e19ec1f983f10cbe018c02286a281c703643b381f7077a129c06683b70222044c39d81b301c6102c20d841106960d2423987590ebe17d425a820516a9104608b81130c22172433f867b03b20df424d816305422a7420b40e38ece033439d81b303ee0ef425383b7022e04440898115096e1d8c2fa84a908e61d942d086110bc2172433f83cb03b20df424d84290b0a161c26884ed098e19ec2088a6701c6196c1fe867288230f040fd81f7077a023c046818705ea198206cc0d9030b0f7c2158a8a81b3061421a871d030a0f443a380d903f60f0423784110836298a208c1850ebe03643b283df019a1d8c2088759171a1d44257c27916691046134841104662d9221ac0d903f60f042378435091b106c1eb443583f60f0423783b703ee12e424683d707f6061c08f418583f60f0406c846f03ee061c06681110226061425780bb017a179421a85f0895f04440898491086a18dc05b8608892304440898624830b03340c2867d086a19920c2c1110226185421a86330172180a06ccb83095e109c066811102260f0c0c28763143e08141018ad70eb203643a84411876e0f0c2084185879a0612208cb8704d200ec14c8250830b2e0c257842707be033408881130786286c50f8745040a080c3a08ad70e7e036613c8594819b03645bf8111022603340c2868f0e12045c208849100c510460888113019a03645bf81850d1e1c2413984108923052428a44758222045400180aa830b044408980cd01b22dfc38481fb03ee0f0c1de81fd008611d427182750402061421584270df61c1438585550921172e1e083bd05e915561e183bd04ea0bf417f8aa10dfd138e2b480d916fe044408980cd08221c2223ac1110226033406c8b7f07be11d412b800709c6081450f44e38856109c0fb81fb03fa) (ReplayFast.packedGroup 6 0x1f322cbc2d9068a06c45bd8a050a6205cc27a8ad2887b05cc0bd843d0f110c86001841b06411656001852a8b27141c0b84591868e2ad410d45418a8210f22c7c4f9035e04b22c6c281050a07fc136834f04ad1626001852b076114f61a281b11415118623081ce860f14f4183458782ee0b640dc458580062d2a25ec345097907261de81f703860722269c1b109a515fe0bd81b8866b002c53542f3866a0bca2b8c19301150e3e1f781bd06c20e3c078456f8142030a2b6c96f084625aa2b3c0850d810eae1d587f28ac3232404288848abf22cc04288648ab30fac12c455589ea04d41dc4321899207dc19081228a8f21bc04288ba8a8305cc0dc453b86060ca619481708a73070c03b452b9656132228bc8a3010a2152288c867010a22d2286c4210895142e45e808510e50e6e1cd87f08a130fac511444b88ce112a19dc23906760db2281c34b049113f60cf818a89e312e424441ef87ce07ba271c49309c513b60d781b311ed138e0b9844c89c3118c22444d582f62472232c46510c5134e266812c89a305ec0b6434186820c5e0cf8182851f0c5c147822a899f0d840f944c7868e14dc2948a930a7d12fe1a384bd8496285c5bd44bb86c2095a184c14f061112b603e805e894f08e453f410f8272043a144c28902722d1a24dc1b312c9043e5a78289044e043c115449991fe021c42b449785b60aea24ac87f010e2672248c87f010a230a23cc87b010a22fa23bc4770112021c4284477915a021442f4473921a021c42c446f84b60182232c0851161116e42c8085114d116642e80851155111604480851119110e3f480850fed110604287ec887f02144694439919e021c4294437835e0ee42818570886b087c29f44318fce021c40644198ffa02143f7441785ae2c12208c883010a231a1fec0d50c0d03a607481df03ce04ca1fdc4eb0a090fe61b0825887e7256446b81af131d0fc63f580850ff10ee60d7812a87631f9c04287f4875b0cf450143ab810a20021c8c39111490e6e04287fe8727231404288808723021442b4379860228f21bbc861010a22ba1bacad5134d0dce283857a86e30b5c16c884286df2ad4124436d800608e4015436b8226045c02e434386560bea1a0c1e103b62bfa194c9ff057107e60fc8194864f003c040823f00510c260c8818a85f30ec41d982fa85ef198c319809d0bbd02ce0d080b285c309e45c542df861208dc11440d78066035a14fc0c906d1051e0a58147031509861a381af1409086e1a3824883df0a1c0f6c259168a09520ebc237061a08a20eac37f070e095a0e8c35b02fe1a8412c41cf847208a209fc2f907720bda06bc13f01ad073618081cb83660d2450141c986ce01da0dcc1b306922812087c2ab04b10196069813500c902ee08780ba835700c454d40cd8546033205ec42501790676134839a83370f94511419787c22e1a0c6c3ed165d05fe1f58b2082c30fac559415f840e12b206cc3ef01b104e601d8b6082172cac5a64107865e2c7a071c03d161d015e1c5805681bf081450940db8242000409940d98082095a06bc3ed037103361528216817b0bac1658003145d02be1b683b106d502361c184a680f70df424d4077819a045c08881070226045406c842f16fe01ec0468161097e02bc05e85a10c7a17842e4821b065217d41cb807703aa074406f80d703b2196c332867f088a0ffc33c8671041a0ddc29c82e080ef023408880bd0c7a044c06680d916fe168410d85f503e201ec0b081150bc2067419481170b9212fc217810700ee196c0af84ce80ef023405e8107019a044431e81170b9202bc08a85e100f6058425f819d022603645bf85a1043617d40f8832900ee19ec1cb842f07f60ff41d6867106fa126c14f8aea817b02bc03d808d02c2036421780cd0bb60ca40ce80bd0a160eb205ec0cd011a041c03d8161015e07342ed819d022e044405b85bf022603645bf859d043617d40f780bd01b612fc1fc83fb0c8e18b4031804702be1a9428881b509fa04e205ec4bf0177058c150864e815f01ec0468161097e03645bf842f019a045c0888107022604542cb86110b6a175c2f68329033a086c2fa8397015e072c0e781c90bfa189c30483ff088a186c310854906ed02be05d8111022602342f680cd01b22dfc2cb821b0bea0e5c30881ed00f6058408a85d7033a0ca408b85b5097e10bc08380bd02be058c05785fd01b60eb41fe84190c3615fc14f83790a8102f625f8107099d02ee0888113019a03645bf808d0b2e086c2fa86110bda07b403d8161022a175c0ce8329097e10bc08381ab0c86133c057c113022e16d430880cd02be058c2fe83fb01b5023606c8b7f019a0edc0888113011a02ec05e8591015e11e40c685f4815f033404680bb0222045408980bd0b9e01ec2f8819d065212fc08b85ad01b22dfc21783b7020e02bc2f4829f06e2042c2b6856f09a2134c26383910bde17d420d84b6815f044408a81130b9e17c40ce8329085e042c0898117022216b42b3856d0afe13440bf85f307f2131c2f7408d80f6036421780cd022e044c2ec86150652067404685af015e038c305810b0ace15b42bf84d1098e184c1fc861702ff0dcc24a40e38222044c2f38393022e16bc2ec819d065212fc083829f06e2290a057c111022602342f38393022e16bc06685d900f618540ce8329097e))) (q (q (ReplayFast.packedGroup 6 0x61a179c3eb05e5104624e840285e7108c1794329828a11c422183d1079a17d40528411065212442f084bf0977087c53644918bae2472194c44307a2104416c814508e20fac19483cd09220bfc15c85350b1e17d2248c00b1446175c49c445785fe23d2194c14507d60ca2221c443028a0f441e6801d08e2002c0aa8608888705141f68329814a002c00183d1079a0ca2208c14507be110c2088aa500061b14264444387a2051400583cd019e2042208c3d1028a002c1e68a210cb50cee211833a87f3007c1c943e987d612ea1d5c3eb07f10e4e0a280a507a20f3400185d707350cd619a8144864305141f583208653033c1cd43218016288a0dbc52b11d505160a281b706420ca400183d109921442194c70d010a1bc2190c01f036e0294001875307a2132449041b7828a02940db82d907560ca41f483d1079a104419083e107ba12441c9827909790c8600586010ac20bfc15c852f0ac61064190839288330bfc22b43e99182021443e43299612106419483ab036e0b640a2844307a2145c1f48279156d0fa61f483dd0a150fa61f4862a8a2f0f8c2a3444387c20ca220cc329075606dc16c8145014a0f8c20c81b107c214ec1a28443140a05dc28b44438006165a194c567088606c41d581b705b205141e883cd0c2e0214194800b000618ec300863f05fe0ae429b850702de05cc091463f8e16132231dc70909910ca6194800b08ca18044594617836e0eac22181b10ace0f3416c81450c2e002c001863b0c0216fa31dc6ed0991185e1e683d100161194300855f06530bfc1944567814a05141d583d10a2e000c2b380850dfe13222b3c0a507a2145c00186e50991145e454808510b5110e22183ab028a000c1e885670a2e185c04286f90991185e00186df0991159e1e883ab036e0b640a28567010a161430b83cd07a2002c23286010c5a22ca2b3c3cd07a20eac0db82d9028a002c31f86010b7e159c00583d1079a18fc300855f0c5b0bfc15c852f0ac6115a315c58506ed159e2b380850c2f055c00183770e0e13222b3c15700060ddc37584c888870eac0a280a50886106229dc893010a2362221c3d10c8202142c2885a883322e4042886c8757007c1d580a507a223ec1c8c73307210eae00f83aa87630f8c1f088ec87570eac1e88b09014a000c1d883e30e4e13221f8c3e307c2256a1d8c3e311d50eae00f83d10756026405288fb0b7e029400583cd0c02265a1d5c01f079a0f4404c81b705b202940058003075606c429d83b10b7e247a1d8c60107350eae04c800b07560ec43008303057214bc2b184570b7e23ac0ab891a8763002c1d586010c5a258a1d5c9610b0a24721cdc91d0ea213220dbc145036e110c1e883cd0c2e0fc41d883ab0362159c1ee83e1073610641a282791415159e00580030c0216fc2b384c88c2f007c0db4443836e05141e8801f088616141d841b7814a192a0a2c3d1028a000c30b8aa5028a0f440db810b11ed06de0a283d1036e00742c2861b82aa1f420dbc145014a25941e88585124105160018145036e0f4431d88050d9213220dbc3d1028a000c0db87230c3506de1e88145036e00742c281550f8105160a2843d83662a420a2c1b3069205140c0ca0116f5051621e83d1036e000c31588030302048459e81450d8d18ae0d9834902ae194c32e84e785fe2c0a21ec3d10cc60b640dc817b087a06cc1a48b7b0a62139c50382d9141a124c0dc817b02e60f440db81570c9a18ac3274663879a0f4432d88208c9b000c091864c8c770b6431d465f88422d5a32ec00b07c618042c28812887b06cc1a488f310420b645bd81b90a62139c503843c8cb7161440846538b0a203a327c58512691936493878107de050c30541b7814a06dc325c00307a21b3c26488088c93108423384468c8f0b44321c42109c727ec2bb816f09c611f22c3c9fb02e1150648f8a95039506de0db834916f614c427380a50b0e281c16c83d10c76250447585410f0d161e0d981b5128106de1a48b7b0a6215d405a80a500160ad41f18585036e02bc2c3860107a218b40ab86428b0f0b641a482b5041204fc0c4866d0b0e135447d45878b0e29944cb41b78b0a0f8c1a48b7b0a6215d4052800b07a20f340db891d0c861804316464391f6246c0d98a7a836f0d245bd853109ce029420d8585036e23ec32181b3140d190e3c685870ef919062c288a88c7f1614431463b950a18e6298863789ea2c32319c53109ce15ba316c585123d18ae13c84be8c4f0d244f14625893a10022f9c3cd116106de1f185f282670f8c0a081b70265188e1e683d11205188612d84068c3f0f7c1f089a48c3b0d1c12544b1874612c22c6c3e10b19186e26488e68c2f241c39e84c88c2b12a427d46138a6213d4566439180061322190c00b07ba0f2c19083908c23106c1ec42f3893a0bca305c26f080d18263e88a210f9917f612d85908beb002c47b8ae711e50bce226844903aa0bca2f9c14304de10122f8c1b314022a122f7c3cd08c915ee23f85930af517961818a468bc324ac2eb89268bb706c42ecc457149205c22ebc00b15cd134e1a284d30a6e2dea2b2c34914f513c62b28a0686db1274278433b893a1132052c33b039e02941b645cf877a07dc1db85cd86ca17260df80768b7f000c56c45bb80062b322d7c3e10c0116961e6871c8b3b14d45bd4599879a) (ReplayFast.packedGroup 6 0x81c1b180ca80b72cac02d467384b627da326c6730e9619343a7467384f609fc3ab46718aba1974331466d810a032a2e6c0870b99198e1db81f7077a07041b180768cbb044408981f7011218c4594465b8856287a2e6c3b703ee0ef404285cc80b707dc0fe814d00b6193c14f465387be286a327c1170226001c5bb429f83fa07dc0a6805b022e044c14f805f001200c40d5c55d07be06ac1e5464d84f209f435a41ab8aba0edc1de842b06ca06aa2d8cae902510a7e00281fd03ee0534000829f0222044c50f8b290ab9169600283ca89b3016c0fe81f7029a04d426c8007006200bc2ae86b303560f7c1db83bd06ca10ac00e8a0f0e7d13663a08725022e0444089805f0006001414f83cb07be0f74325855d0e8a0cf406481a7025613e44fa824b04ee09f426c455d876e0ef41b4864a89b301d4359405b83fa07dc0a6805b09790bce1db811102260ef406580c9037a0d8a097c01d0e65014602880bf800612f2028c64d027a193c1028041001a0f44361811102aa1ab400781f703fa07ec348813504b6044c179833d049a014437a812f0191014608b811301aa014426c84e9017e01ac03685b085e707ec0fb818300820824088811300ee032c0e1855d05e61692327c64d04120f0c1de8af68c9b01540fe81f716560532325c07707ef07dc0e0405582920152163c1c100ed015602a826f16b90156104813504b60f0c1de824304ea05240a183f700b6015416383d10e1e1c5c32586ad04f62bc2325c3b7022e04441e1807502b60a42242c33d034e01da14fc3b70222044c0fb83bd0356121421581c1053d12161db811102260ef41b28363090a03220d5c3c1076e04440fb83c300ee06ac0df42c78406283c006814516a607dc04482c70b911906154802c8c7f0f7c5644627836a06c44524583806200d41b445498a92236431389de8a9315244f3834b11b515261a3834511c5031e01a800c818b031c062800c856715242c1416b856605aa174c2e90b750ee60d78ac3077118ee24e83df16fe122c1ce837f06c918ce0d784f90a0a0ee408e816e8aff0b6c2bf45518ae612a42a8462b86fe0e740ff46178c2e187e30f83470692272230fc9d10696270230bc8d7119e0d1446646138c1222d4456834511551826513834b0692248a2facb510531048e00c81228be30f8c5a145ef87020da22a8c47f0aee15422f0c5210a9e15ca2dfc8b3095222ba0b5c16b010516ee21282cc8b2f109417582ca8b270dfc195839903fd0aae1558a2e8b1f097c124458d833e068c224458983b6060a155c29305560b322bcc3a1052d15be517821706562cfa2b0c26b042d130601f804111450e3e1c783aa888b00fc2c640bb898202ea21cc445087107461f581d08abb081c2bc419d87c206722a0c0130ab914262128abc87d300fc1f443ab807e0eaa099c03d0265129e1028a5688cb13ac5304417840a14221fcc42307630f7c50741dd83ba06fa1c9c49d09110dce143822a836f007c1b981b701320ad429d41b786e60e4c1d883d107f2108c2b783470a820f7c24e8a1f06062dc40028a6d034e06dc0ab8ac887f30dcc1e8810b082d0dce1c9842106e6080c50f8465076215842538aa512dd0dce1c9842107620f441b983f90ade127450f86490cbe0014168817304c206da2b7c56f15cd0fe61e8815500360fe45a087c48adf245c3a5839086e70e4c23283b107a20dcc4f1456784720f6a2b0c20307371084576439381320ad41c9853b079a0f44085891c87270e6c1018a6b07620f341e8810b12760e4c493439b87620f341e889e107360dca1d8c01f076111961a4846487630f341e88099056a0ec4085853b082e1186264891c8763090c10283cd07a21184085850909da2a4447983b10c01118610283cd07a20fbc06f86010216118448e45418216247a29dc3af039e08e41d083db065e0c6a28bc3e1021d1326102844b87d6033a20bc0990a8224821cdc427068e287c2638005073606dc20b81af0895131e2138a1f001206340028309097b045408b8024872706cc2c984c686e70d1c25e839309920b4416c8373108d13262f88328897b105c29b850706420ca2232c5f105a20dca225c63314d90fe600d86b506110e4e4f581b3039605c428284eb0add0dce0d983728723001426443738842112c3248173092605bc1b9847c866b08142c5432982162482087c03b021d0c860d98170828b0f341e8833507260ca41fc814506420e4416c84bd05fe0ae4297853113e2148c105810b0016119458e8376897b175c25e420b84f22a8c1058246897b239404288a086430f4419a832106520fe40a2800b000611641ef84bc888712743904321828a110c190850b87d6002c00184bd897a16fa221c14507d60ca41fc800b07a2033c2f7439186520fe41e885888653145c16c85170a160e4429d8443065215841a38b7b0a6213d42dd4561828a000c2b082ff0c260ae22b0c4710016268c30f8a228a2f0ca40a283cd0bae20ba1c8c517014a0ca41c8453b801605141f5850b016a000c29d450b828a0ca42eb862288870fe41948561028a0f7c434850b088515860a2844307da000c05a800b0a770ad425e808a88870ca4221853a8a8f050c203453b87a2239a28bc0a506520f4447d4329828a0f7c19482b5016a022c0a2850b8016000c25ec4c9031e07dc0918491819e)) (q (ReplayFast.packedGroup 6 0x2d9a00ac01500a91346013811300ee180c1ad86e103661bc225ec4870d5112461ae803f0195121e0138115022e1504241c01d0dc9048e0138123079e1b721d6c0270d66006c371412f840a04ba0bec2050016081c1798124825f0edc08b8111078605f403a4125876e0ef4102820706c9009e092812f00820814013867b0e620eb4006801116490eb60138087037f051439b412f824a009c0978697006606fc0a1836a837f003c34b412f804e1cd41db81170222044c1de8115025e021404386c90df61cdc1b280d5068e05142da85ed0e6201ac3588541037d04be0928027025e0ade0aa86b0825f009c092812f0df600f425e82f2825f04bc1db83bd016a13441b2412f804e1cd40928111022a0c6437d815501561ac417e812f14be1cdc29f85310a4608640ab8738843309f430e412f804e04940aa812f0d6106fe09283b7078600e45b1817d82b20a42092c67b024a009c593412582fa016c2e6812500ee044408981f7037e2cec065417d824a01dc088811303ee06fc1d6866c824b009c0be8125011e13443584125804e05f404282bf056e1cc402d86630432006409283df040207ec0fb8490843305f404282bf0cc6009c15b87310e6a016c391833d0e22121c00b86790d2e069c2418219026e18844fb4487804e1c441e0811702260ef45168697026e121c12d83df0526101c24e82f4890f0cf45568248857f0d741b08684856f009c0be8085057e1a5c19e8111022a1cd412f82490a4a14cc243803701561ac417e82b709a3009c25eca5f025d0ade39b86c905b20ada243c3bd07860afc104827500b6044408980c90ce2120c10c8406857f00c402a8015164905f6013811702260afc2e7817d006a28c43988475801e015608b811306d6015402f417d804e05f425e873082fb009c34b82bf076e0ef41b3872302fa04d409b8711003204820bec02702fa1c442e7820504d227f405c85ca82fb009c34b85cf07d608140fb81fd0232053408c80270df607ec08981f70d92060c06a85f702fa033c39d42bf83ee009c37d872303f604440898115010e11d434b848700b61b2406a80ab057e2cac3888183026e17dc2e880910bf5121e0138a5f0e66021c2438731004e12f65958b24890f0074358848580260cd223ac02714be1ccc043820713e60074358413183ee0d6c03b81bf075a1972047c0370cb9009e013808f010e081c25e800108ea0b0c2428a1f040e0edc0888113077a19c41b480c902620f2a242c35b0002081c1e583e115da19c2225c05b00c5009e013808f010e07dc03b844b037e070c21583ed059a023c10383c1077a033c17d444b8222023c04381130196105e00084bc804f08f401343ad83ee00fc02081be86330444089803d019508660fb84870381009e08b811504320004013422184d2085a10cc08f010e081c52d40f384260b3205bc42515d902b60e48b13082e173a047c193016e02b410e83c1076e0ef418c8475075a021417a821904ee023c0a2844b0eca1d1c17f8a2f045a088428e89fb0a6605c424280f28897023c1de83c105ea0edc225817109a2069c365807714520a4a225c21d076e07dc1e185050a6a03cc19e8077037e08ce0aa81570531023e0fb81fb030e0ef41e082f50ebe1b4c0bd808f02aa08ca10cc0ad043a04441d68007022e01d410c8233803a1ae210cc0ad043a0eb404281c9000e02dc0a282190a160fac12a8259067a03cc29b850702da09a428a4219815a087408883c1076e0c641d68145022e001c03a83bd016e0bd404284750b9a0d9403b81a702ae05c427f850513e214d40798233145e08b410c844b0e160d1c3ad444b843a2c64558864d0d4d08663b287090eb20bfc29f40f3857a0aec17f876505b61b5a05bc0ad043a02dc04280f2816f0724056821d016e03ce0c983ac816f002c2648a210b9902b607980ad010a02dc00581c90846288433e8a0e81e702b404285df028a002c05b80b90e7d02b6056820501e602dc2ef8111022a02ac17e8219089607221d6c3c1076e044408a8ace815b02b407985df022204545b7874b076e0ef410c86ff06ca0d1c543807681e702b405b83c1076e044408a80090d4202ac18c83df0c0102b605b85df0222045405582fd01e6080c00682190392108c1d680ad0cf1145636581770e250eb60fb8a21037d08ce37e83470e81086608881130192032c0d383ac81e70fe435040b98d06072205bc3c1077a0bd405b86cf0daa03cc05c83cd0d9503ce36a83cf0d8502de05b8219010a177c08b8111022a03cc3a880ab05fa05b4282853505720b642a0874681e702140888115162a02aa05bc1f703f6061c1de83c105ea177c08b8111016e1bfc384817b05b6170c31a80f30a2a045c2e181130c0e04ec3478045027a1952079c5cf027203ca05bc5df016e08660bd817716561c7205cc233043102de0fb81fb030e0ef41e082f5022e045405b82d905b61d1c2a08750816f044408986070c6a02e405b8a048bbf1a1c3a6408f8e06044c0fb81150e5606fc0d785df0cc2023c30146a1839200f434246878d0e1d0c1e88b2b0e351a461e6875e8d0f045408b85408d0b0724088811303ee198c0e0803f01911a0e2ad8a210cfb0fac2e741c9876e072233dc117022a004c11e80268cf3000c00083b70222044c1de807701920d9233ac3b70222044c1de80090016) (q (ReplayFast.packedGroup 6 0x24608981150ba2011c2ee408f803e013a02ac3b70222044c1e18055011e00f404881a70192072405c409180aa023c05f809100f2013c0aa801b0d6d02461198055011e00f404880bf030e05f419e804f05220a8400d82b6854300f4179804f16e20fbc0c086d70c020f3436a429180aa0a360278155054108ce02a808f012202fc0c383b707860ef404483630393029411982ee830f00f4088811301b2032c0448159828a1d520a4c1450d3d03d61e686a2817f015405f804f01ea045c089814300c503d60aa828c817f023c02a809104be013c00d811102aa00f408986b102e214144fa8249067a02fc06540b9876e044408983bd00ee29f40644091809e024402a409d809e04e41fb408f80aa013c047809180360554359408f83ee070c02a83b7077a01dc1b481c9011e109406f408f80aa013c1e6801b02aa1aea02ac3c103f6044c0fb83bd03fa07040a4809d030e0bec02a808f01ea024439786f90d8e1cb40d981588123044c08a80b9079a1c2436a80d50c1a174c048860282b3035416e860c81eb044c3a387250dfa1b2c0bd80b901aa180a047c0550aba02740a481170226023c3a386990e4a1bf401a806316e604d421b8712811f01542ae814907820ef417d81f703f6061c04e81c101ea023c01d847505821a8a07ac11702261b0434586d90d8a018c0d8813502b1023e2ae8291006a11d202ac14907820ef417d81f703f6061c04e80550d0a070403b83b70222044c06482bf011e160c07a868b0d461a64160c6a509061a520b0c137086d02760a48b6c80ab05240fb81c100ee07ec001864f02c2022416282c1030e0bc402a873b0e7a1c8c34b86fb0d920b740da809d0cdd01560278111022a015405c842f05ee1b5436086d902f2056452086c280ab015434a442f80ee0cf40278111022a02e417b817b02ee1c24351871d08ca281a178c1f703f605840c381c100ee0b14044804f0222045439887470e4a1b2c05c817b05ed05860fb81c1078207ec1de82f102c2061c24387470e4a1d243a186cb03620b6c2174487828a1d7c3b0872b0da6120e0d882dd085f05ec3304149829202fc34243f7803e1cfa163c01f0e990a8600d86b8837f0f1c2034161837e1cc20a4c1f7038201dc02783b70222044c1de814902c2032415f808f0b060a4407a801b0d6103d602d804f01ea006c35740f5809e03d400d86bc81eb045c08981b1053e1acc35b825f0cb203d42e2429f8036013a148c04f051b006c3444245803e1cca0b1c4eb140d0586097855c82b317042c384f68293001c338812f884a048e1038a5881ef007c34d40b9835e06c4386409d822e044c2e380470c19015602781fb0222044c0fb81fd022a1cbc36386f9036603542e985e7013a183a027c027022607dc027825b0172001c327868d0d7e03dc36f80550dc6097c0a286e70dd205fc03c83e10de2071436d8257036a0354160820d0c19015601380550dda013c12d80b900062afc374829305a203dc0fb808b02460aec19e807703820fa402d84428247009c027825b017203dc36f864f0d1a14c427a815881ef009c35f804f04b602e4327868d0006001c02a86ed03f6044c0fb86e102461b6c04580d5157e1b8c12f86e702fe1bc40e18585036603dc36e4123804e02e404486e9028a1b8c01381628173009c05c812f097902e601380b90dce013c12d811702261b8c12f868d00c60524091412f8172055401380550dda0804027825b076e045c08883c300b6110c2ae8663006e0bac284821500ea088c148810d884a2bca05cc12f004e0434346804f04b6015437681fb03ee1b8405c82eb00f2058435f89fd0db6070c36e818301aa05dc26840b9804e091402a86ed025e081406f82bf01710916097802700aa1bb421284230d0a058e24381550d5104be01380550dda04bc541842508461a82097c027021a1a3402786e307c2081412d849102c61aa4146812f0795058e0138483009e096c013810d0d1a1b8c1f08491050e283c097c0270dd6013c02a86ed076e045c0898421084a108c37784b90d0a1bc425485b7027a168a086c04f04b6009c08b8113006a2dcc5188b4880f3022414f404f804e013c35484870a1e13fa027c027048a1a3409786e7022e0444034803b02aa1b7c03a815b04ee1bac27f8137025213cc27c854f09b6103402782a102c601e426e810c848b009c09786e7022e044c51880350dc600542d1412f804e01543768243025e016c12282c715ce0c66004800506d50b1e0138245025e090c02d80550dda0f0c1de83df093a101c2ad8274848b04bc0fb82c7025e090c2ae80270dbe0edc0888113077a0cf41b18249011214a426683f70192160c346815989fe04ee09b8128825f009c21786a9025e00e409d86f1063201543768117022201d413b8159048a1bac290854f0ae60e6c377412f8072080c097442f83ee04ec2178243076e0ef41b48538885f009c12186750a1602243748145085d142e013803d00aa1bb412180b705e50c66013833d06960d1436d86e901120c6209dc02702761b74287802700aa1bb421183e3143504ee01380550dda12741f182430ab6045c08983c3077a04ec13a85f089ff009c5964491804e097c57086e6857f0444089803f057e032a217c4870dc5015602a842f03f607dc0c3429f8222044c248412382860a7a02ac0270246) (ReplayFast.packedGroup 6 0x18ec0024233867208ca0f8c3df063503ee0f880fa83b310ac0ec418b810a062a195c00b07950c6e211836c8633119c210844703ca1432184c46d07ad01be001806e860f0fbc57e41ab835e06ac09642fb87420e8c20940fb872e03ea0f5c1eb080d0bde1e7896085e70f3c4f042cb8596265c53288fa85e30f4443d42ed87a226da16ec2d100090b2e165817702f2210a165c4d510110ade0bb82b6855b0c1c28941a5879e274a098c3a30971014e247839d0915001619d80050846127422381a5170a108c1ef805282430e041cc8076800b110c1ef849d08060ab42118447000a192420d846b06da0e0403b400595ce00141ef849d0806108c223833b034a107c0908131073a1624245413182622dfa163c3d1111908a6134822106660a4a07bc00301ee08a2162c429059d091e1a484f1150906762e081b503550446144804107c2016c0cb819d16360154123837f02210b0e103842915e50b060038001002905ee497817b11fd0afe431885702f61f9a15bc80d109a05e441642b388460f7c1c942ab85d616ea02dc28100b50276028803b013a0a0c58d42a1807602e214fc1b306961512148c28304a90a3600b856080630bac2128215006228ba077c1e71476077c0774019803214aa054c0a9045109d617f82b884c710ac1038a10824b0e7c0928367015e00ec039838104a904961cf81028227076c08940f787420492066c01300df073c0338645075e0cac1c383a1019a01da029c0f7079500ae16885fc8053080411e801300ce15a40158029055e003403780530095093e1d283a91645093606880cb03be0e32123c2870135091613e825f048d07661ad82cc81c30df40ec80e084670efc1978229053108c6173822580260a4a056c3cf132d002600480ac80f7076403d41ff937e06c44a641bf837e111a0f3ca390b010186007802f00c2079c02f41fd93f614cc2bb816f057610ec23e41fb883629320fbcb1b032e01e411040f187de0eac1b081bd01e107be525817083db0d140d88a370575074e48183cd11f107465c4890d125e0b7440641c987a224fa0d5c4f909d603020ccc19903a610cc1594009801228420c5c0fd0155061e065817f83be07020bec27d02cf178412541598952103c096414980361ef20a3c1b1117d005621282eb0029050e11c802882730f444a8410f87d6043a00ac015059504c60ed8062802b00541554125802a15ba08bc0150c55045600a85928227005427e4111802a17d207bc015072103d600a844481e700540f640bf802a0c2205cc01503a102b600a81ee814700540a3409d802a0bb204dc015168d024600a8a98811f00545344083802a28ca03cc015046101de00a81fe80c700540c5405b84c6016c000825480b708bc131821680ab09a4554402b8056028c0d0833680a300ec0ce404f801e2942025c167010501261008600808f09a458d8001042d005633d8014808b09e453c403584d20f842004031800603ca013c429143d00560138031002a0fac1f7824f0c95009e023802703f606540188045006a051403c82050c021a42023c0470062011403c82bf00920a340278111022600c4022803f0192069c065833d006a060400f86ce809309140274047814a00c400a81110226011401f80cb049a0eba022c031040a00540fb804707c201241e580450856070c03b824d05860892022c049008e009c1e083b7008a0c6c11440498472011e00a803500a22bec0478b5e808b00c41f08205079610a40564031802a00d402883bd078609d418c8475000e00c401981aa806b005402783c3077a007c00d873f0d662cac09c815509b209d4007802f06d5005600a83ad002a027400a804f022e044c08a829f0d66055402d8063006a1a6404d80450092011c02585a88093045c0898115008a174402485a6806b005408b811300c602e434c4015809e006c02a809107d2013c00a86ab0272155a00ac0bf00aa02440278015007604c401a86b8802b013c02a809102fe005435c8139058d0056048804f036e005409c86b0802b013c0db801506021cca00ac09100aa0fac12b833d002a013c05f801f0e4e0af429884f5165604ec38b40bf80aa02441f4804f01b205541ad829f0d721aac01ac1b70d6100560488015009e0a7c344813901ed0056048805507d6081401a8015019e2daa048c117022602fc04880f50d1e018c0a1805a81eb024402a81fb0222044c0fb81fd01ea00f409286310c9e052207ac09100aa045c089805b00c6110c07a41258222044c01e863105e5024605f8055024a097c38080910222044c01e863102b20bca092c04f02fa055402d8045013602e609280b8808b044c08a80450ba905f60278055017e006c08881130d5605f40c3803d037a18c406481450d71061e027805b0d5e2cac02286ad013604dc05c4045822e04542ee80450b5505f60278111022604542f4809b0ba9049608b8111022604942f480450b79049608b81110226012c02485ac817f02d402a83b7077a05f40aa8091017e069c03b8365034e02d403b81250cb5024608b811300b6018c02781150e521a745958719026e02e404d8090817f045c0be8155016a04440fb841700ea09dc0c3825f017e282c19e85c8830f28245958b5a82fb013c00d8b2b16d102fe08b811308961a52048c0910b5102e608b8111022618bc2f180470b71))))) (q (q (q (ReplayFast.packedGroup 6 0xf5e20a840c87ab09e430e43c7879e0f444e243c3879e223a0cdc20703350f0657c8988876f0f44445429787a220ca015c5690056019a0a1c3d11381020600783af039e050c1d08081052d0eb61018a4e874f0f444a7439f87a226d21cec3df0ab50e5e1e789a08637108c18d42fd87be0bf21c9c01f10f501662c0805903cd0d561e8894c8623051422d40f18b321f0a071c3e901c60ffc078430f87a21f5a186c08514b50bf61e780cf0fc10ba600f885483a30b4400281d085cb0f3448e42d7819e166216ac01f0f710b4e1e88986859f0f441e789cc854f0f3c4b9428f85a2019a13dc3cf12a902ae18680b1015509761e78798841b0f441e787e083fb004c04e41ef85a20b6c00289ba82fb04dc0bb83b882930a141aa851a82570f444dc412787a21e4a08ec3d1079e26ea080c3cf135103e61e789e4817b05545bc8aa1154e0a9c1d08157052d020e01480bd01f2020c0c981550291020e07c80bd0106232c0c983968107020c07c88bf070222dc05e82b5023a02bc30b88d7038e07ec0c981490326214c1478101024e18f207cc3d101f2020c05e82b5070204ac309817d02aa0b3a0bec8a3116a17cc4528421075a08340f6412b8256131c05e412b8be602f404182b503dd049e0508a4481f30f4404180bd056a0e044548193023a02bc309820301f20e6c2f940f9914a22d410188a30c4e03e43dd837d115e049c45881fd09ee04b207cc8b51146189c0e388a50dee1bcc034828f02b6040425b88af0c7a1a040f680f909560b5c16982d509de22c4289842104ba0eb208ec393017b020c1c080bd02fa0f4446a811d11ae09ec1d287bd02b6234208ec083017a05f41e888d5117e0bfc15a83cf11a6108c18d8005034e0b4415c85310a6e13d4283801d02de1ef408e8155025622da115c21f166d05f605e80830702229c459822b116a09ec1d2817c859f00743dd422b85fe0e9c15c852f0a6227c4291801d041605f63dd815b115d02f605e817d07a2232a0bec083056a0e041e8822b0c2e0b3c46a822b11ae05543de815702fa2342167c8b711aa08ac46b81fb0c2a0e44468422b87f20e7205ec083114e22a411588b3056a0e040aa87bb017a22d4309815702fa22ba115c8a50702228c15a80bd015e071c45a861303620e4445a85bf077a1a0413b84b1045502f61018ae70be5020e04180bc83df109c233831b093a2b44224408383de020c0c98853076e0b3618881ce83df0e7c0f783d1116a228c45282a58c4e2a420f7c083004f081c01340338066293a041c083059a07bc17e808307020f044658207054a2bb4212839c854b081c152810d07390a9646a88d7038e07ec45f88d1095209e41de801f067a214c21c839d11aa235c46884a9084a16ec17482cf05ca1fec18784b102ee01dc33b8667083a0a941ea4397803e214a0f7c083059a020c1cb82fd01060f040f783e314ba0e720f7c39d11ae080c08688d1095222fc0fd81ee87830f4404142fd81060614166c3d1119d020e45388ad030a17cc1c088b5115a0bf445483b1040e109457688a3021a22bc13c88b50b7e021c0e38627077a0cf416682e9059e0b9418784b100ee19dc20e808307b10ef6293824a85fb109410388b3021a2bb42df88a3114a189c0f7c1ef05fa073a1ddc4270ca50ede00f88ca8763007c42843ad8c4e092429285331596138a1d4c17702d90e9e16882d7000a22c21c9c427076102f61c988ce80630bac01880bd042a0e642f743a584f22a321d1c20115e50e7e1e88207079a02dc458439d879e234a1cbc3d111a90e4e1e888ac872308e4308438d82ee0b64523438182160e0401488cc870f0c640c1850c87030f44455437f840a16ba070c0e10c5201ea1b9c3d113150dae1e887d886a7061c06842f9826e2b8a17ac8fb05df0f444c142e787a221aa164c3d1130903b613980ec8157040c05542b3813a07da158c2b3074e07c20f5c1eb16010a0e0448abb1601011e15382b1008d07a6175850901060852046c1b302dd00d61f08035032e023420240d985060daa046c1e9011901e6177807901b10a8e0098a3484e30b8c11b42218442250424d88b8844309c411081b5133509c646081b111c5094606a819c845f0b3c164842505f1088e135803f01120932110c1b3035e25920f5c3c705990456173827080b70eec1df82f5045e08541518aaa80af263c254898880ab015c0f5400187c20154134805b022a065c128800104460882148c03b05210bee0da82fa867300fc1a78258841f0aec28c820e85f70d2453a41498292214a143c3d110cd099631c8a80846f0d4c19c422784da099403b41fb87e6051e0fd81b5028d07ee51288b680130a1c1f381fb08360bec1b984b500121204200826504da089c11b807686e70a1c0fd820506e6117c57942fb87ce0bec1b9422987a22742030c07d00c1027601d82690452065c14984c5013a0bd2199c423093e1122183c8fd1156248c0db885c855f0754199807684f709ec54640c7801e031a075c0eb070a0ba2090c32f055e0482146c3ef060e0a0c14640c7840a031a02ec05d00be04d4339437d84fa282a1b6cb8104ae09b403b428d800e14b41468afd03aa0ccc1b5c28b00ed0da600f885686cb05141b1c01f09310d461a3834913490d361a88076812f027c04b433b955e125a19cc34d00ed0cde19981168637) (ReplayFast.packedGroup 6 0xd740ac403f81ce061412680e7007e061402640b984be178456d404d803e074442b403f81ce061401f804d0486020c13c8193154a241c0918904809b039c103803701fa27cc05c803f04f2064c0ac833d049614842a7804d120e02ee2b98904809b05c413c824b0a42147c292854f09ae27ec2408785102a097c54881a7035a06a40b6840d019205d406980bb00990566103817e824712a41a58486817300fc12180e7040e00a447c89f3024602e4217412391f209e41218915024623e448a81b1040e064c48984a9077a0cf40bf41238106064c5c58912807f00fc091847482630c142ed412381ce00fc0148123084a007c106403f807e077c01f88fd007e10bc01f80e7040e27cc05c8b09125502e6103835e807f07ac01480e7007e064c05c81e904a6189c0ac8a910f8102e61f5842b06b6076459882c502620e2424e8342807f00fc05c824d849a07a2129c01d0f9d093600e8b090f8107ae12980e7018e079c150826716122a9445a41e78076081c1ae80fd049a0e2c0f541df803a1f1a0bfca3b02fe079a0e2c1df0389056613f815880b3081c1ae80591471099e1038623084a2962129c029121600a4073825305420392129c02911f22c2448a40e5803a1f0a02cc05901ca099c129830b01b1039e073846501ce240407388f10052064c48783cd126a2c2424d8936825b125c54840e781ce124407382e901ce00a4096836904f22a4429e81a704f2007c433820d080a2dfc09a8307867a16c2096c0e700520ed455c8307025a0ccc231412d825a2a440d783b0876b039c0148ab908ea039c1da8483018e01cc2318a910362106600f8866876b039c0fc80c700e6007c09681d19612219a0e0c1a307b501ce1d58073038104b6227890481cf039c477802911fe064c4868b0912660f7c1e6892f09322a42073c12d005223a4073880305b20744105c19311e9074617f820a825b064c0738279048604b40418b35154a2412096c02901ce09e409681d1076a10641d281e883a3074448283cd1272126e54883df0933108c24e8497834e2b220e8c2ff03a2082e15c852f0a6227c4291820a876b0ed420cc9051026134c49e43b584f20bfc1d2890705360cf454f8a90825b0ddc53983b50536229c48a833d03a20ae4298801d09ea1f0c51d81a7025903be12d869281cf039c47688e701de106445143e987d223d220cc0c70ef600a447483cd11e6200c16c83d3099223da077c0e7005223b4474880305b203bc47688e907d30dfc21b40ef818e23d417f82b90a5e158c00e87bf01fa070420c88f681cf039c077842f11f903be01480ef07d2113c482846386fe188a227c2ff079a240c40282d9057214bc26485630832241a1f4c02901de0cce54883cd035e189c45884c9116903be47c88a7003a1f0c0c9803b100e0ddc0d781cb14de280c48a8911067a0ac42ac40e781de007407388fd0f8e12644058497079a249c16c82b90a5e14dc2b18507031e05445158455148e018c495846302e60cca073c01d018e039c40287c105b203f40c981c1120a18b448340e78326007406380e70f9e03f40e08171961224f2073c2ff079a039c3d987cd05b20ae429b8507099228ac3e840e7818e081407e81c102e2039c40a4171818e03f40e082ff079a0b6415c852f0a6e158c283803f031e05440b68a2b02e2115403181731276069c23184a307c228ec1ed844f06ae08fc15740ef8052242c10280c7003a1f0c07e81c1032603ba0e0c03f07d20d8412640ef922623e448a80e78362139c19e8a3b01de079c07381c089330bfc24bc19312510dde48682ff1225026604c802b06ed0c5600e87ca858b0c541624491803e217a244c3a50fa1121e0da83bc8907007400f87b6890306c425483bc88eb007c42e4271803a1efa11bc27905fe132c16882750a5e14c44f885230ad62c620f4c01d0fa1011e00e87c0806b07a41348197006a011c11b827104760852236c1b509cd119600f88608567000c00382b288bf00743e441e984d20b0411881e9163511761f0803b01b2089c12a444b826e2b12224c243010111163b485810ee510ce32185248103020420ac1cf08ba159a204c2d907a706cc1234081866202021c8c33d162d0cc60e7823906620eba189c005082a0c6a036c06d0185020616681cf04720ebc1c8853b014e020432042df84fa2e2a166c313059a0b7a1e1c3d308110cc619883c285bf0b7c219856708da0652143c287112110ee2a1858e887312a41a584fa839307244734437879a0f4447943c380e200b20bcc17902ee20e2106c20d07a20f0a106c863079a21620e9c37303a503c610680f087670f3c4d7436d80da29e210bc437122902ae1d980aa80f301e410b403584d200d2188c31108ed088e1ae822285070f841b64233876608ca133c35d05050436103810c8463099c1184437879e276a189c313039d10ce5638566885f2a94041442188362de20fcc1f902b910764f9878a882f270408487aa86bf0d7c1c58adc882b0b445ba4413826e0ee2208c03707fd0e2e0f3838b01dd0d66573895481ff00dc1ac80ff0195103e1e787a4826304c424441a587a2069213dc3d104f5101e41981090ed510161ef84430822096c20a8a7088072dfc5608442880304dc2d8430d84020c321b9c3cf06e50ffe1008a5a87ef127421183df037a2b221f9c3cf1359)) (q (ReplayFast.packedGroup 6 0x82a025c03f059a22a449080291212247c16f8093122d00f601f8039059a248403587c5013200f4025891704fa022416682070a96296c3be8909048a14842a7801b10b6064c2b9891e81330b340af401380260052035c039007e01aa049c2cd01be1094172406b859a23ec4908b0902aa23aa025c03d059a026201ac03b006900e6025890701ca229447f8349100a00e4040806b00820a2404d87c104ee0a0407b88f916f6006c29788570a9e064c05d406b8096241c07288a511fe0d24402803911ce033458688f90b3a13e2025c0f3009606cc0d48039010201ac020809b04ee0a1414080f701261f2400d885f0326075c4988551067a0a0a049c1b304060d242a880f50036024c0528033015610240c040ab8ede064c3c1409382ea244a035c03901e6012c0d98081019a01ac54888ee80d706cc03580a5018e024c548880281270b641e980930ef501ae403809311d1012e07981a90fa220544998039010203940d5804107de026c1428281020603dc48a80a5036e0b641d6886701d2012c3c280ab01aa01dc0ea85eb00d616ca0d5c4ed152223da0d4c331007103ce01c808101ca22d43fa8331054a228c26083ef0f7622b40798277050203dc45381a9067a2dec297854f0ae6006c459819310a106a61f780f3050a006c42881d7050503de101823501ee296a0c0c81303261f9a07ac7c30f9e06dc0ec4079940e285453d403981ca00fc40488fb1242246445481b3069200e43e280791212051416c8b7b048e14c43be8523018e086448b40798f8a024c475857f123a0d240d98079122e0b7c599827d0352247a03cc01300f209ac106409386922c3427c84f7035614d44fd82bb0126023201cc809123222a41a481b303fa00e40c089088073246407a803907fe2464404828d041b1df414783d283fb22a40d98919101223ac0fe8909028a0b640f68247122e031c3be41fd915224640fe80f58056245a072c0e5041a087407a8080843b0a24040420d81ca00fc0aa87c50266079c105c01b10b5039601f80e50486020440488fb124224644758345036207b41be82d105b20b6c3e28909123a00dc009830d0526216c12d8b71049210cc48f40e783621852072c03f01ce039401f815f01eb0ebc2b3823301e9057e47d815f124100060008aa081cf00fc0728517007e039c0f5c8fb02bf2c2447540e78a2e2482072c081122d00fe07380e5002e00fc104801d016d02c6058802c816f081c05b80f081330fbc04c40e580520392075c207016d0266044835d02be2c045c08299049e0e84111822e809b06cc05c4017802e00fc0aa8314802f039c22f80e7002e02640758017003a007c0ec87c7009a082401f87cf166a020c0f4c3f701e103ae00e84c902fd0266073804701ce026400f80eb003a07660c987b681d700740754099803e02620bfc20901e102660bf803f002e0fbc1028193013105fe073817f003a1f443dd81ad0f9d05fe241803f02f7053c09981de81330824300820c802f005c232801702fe2494496817b0132243a0bfc17b002e0acc487417b802e0c5400b817b121d005e00b803f02aa011a00bc03f002e05fc0ec8915003e001c0f4885883b324340ec890b04f2007c1a283a50622244c0d983d50a4a2adc3238b8883b3243400f8311069206cc2738807122615fc1bf8910835314943238ab682ff005c0bf81a903b2007c42f8007007e07a60c681e7829e077e0c7806283b3007c01f81a907da002c0ec8a2304f2077c1ea8347166a1494409853306760aec16e893883bf00fc10e80830abe02141fb82ff063a0afc0c4866902aa0a520ecc3ed00161164511815503b106a600f803f07c606a4499843108ee248c30481b3008a14942748577140e11f43bf849304e6151a0d4c03f003a186c0d481b303be150c1ea41df82aa1f1a0d4c083010a0554241417f8566005e072801702f6064c241417b807e00e41ff40e581ca039e0aa803e809b09e413f87c6802f00fc0d4803f01ce01340bf808303be248c13c80170072117a00bc201007e0fb410e800d101a005c3bf80e901aa055414a855b031205ec30241df809a05fc04183ff00720766129801d095e1f1a073c03f01ce06a600e81550f85039e01f81a901ce0764499893105c2248a0ecc201003a004c52a80eb81d61f3a0d6c3490366139a0d4c03f01ce020c0bfc03d07fd03ae24487c681cf00fc026c013094d00fe0268185005200fc073836511f1039e014803f01d605fc00f814501cd05fe00f8029007e03ac552845a809b00fc014804d010e1194044817f035223dc47388a3035a23b40e8c279053d06b6043885511ce022445181b301720fa20d4c08706d2021c04482a5083105fe15a801f08e5013601f8029009a243c0a2892c809b00a401f80eb009a051447f8aa5003e0c42026c029007e03ac026801f02eb064c42c417183220e1a075c8e9028a23ba026c04d028a24cc47f8145126206c405c80e7954a11da05cc3050bb1013647c891506ee176c489403f807e0614073403f807e23c449b8b09120100fe0738185007e0ba401f8271007e013401480e7041623b413c88f711d2081c4f980b90ef5013601f804d04e10166103858b00b2079a026c0e7007e23dc473804d1146071c0d98193018e00fc451877b01ce200c06a88f711ea12a401488e9096618640758436809b) (ReplayFast.packedGroup 6 0xe3205dc9e313220be405d40678092019c073c83f1232279c4ae899302ee06c456281370f42042417640678092019c4b2802112b60d1440d88eb128205dc07380830442015c0dc850505b213ac4a68a0702121e1a073c067009223ac068c3d108222532033c15b00cd02ee3cf8109073d019e01080490176019c4208845105220f41a280e680cf02ec010804900ce034404180af0a92071c11080a180ea01ec3c6810905dd01ee03481770c6615fc02b866509d614d4280819f0306079406080c3057a15d433f807b014211fc2be84ef01f5034602480670176034407ac3d10822260a068c177036228740b740bb8092019c046c3d1005226fa033c921161223ea024c0670092023400f819310e102360108049011a019c04180af020e064c09081b501760d2c068882d0a9a04dc0a1876c81a30d2c0da80d0817703d405d4121803e2272068c07501a2050c3c740d180ae18dc2804049811a0084033808302420494024815d01a2058c40f81d1102d058e00f81630a0a015c0c9886882c727d429a843514f103461a4881d128606cc0bb857f140a03444b5415d803e064c43c412591ee239c0c981cd10a90486033808d0042020c0e380af0242064c0928349036a16840ae811102c6007c3f54163869201d400f89f30ee105761a4815d10560de43f7415d869201d400f83b702121dda092c1250222028a092c01f1135048e13c8b068243020c0c9812108ea007c06c88568243241c4958867060229b2033c08d0042019c041812112ce25d44bb812302b625c2091c27917162512090c021011a019c04180af020e04840ad8125036a0d2c0a1815d0246213c03a87b082bb212c03a87ac828727cc017807d001e16840e2805c824b2a944d5412384f2048a090c849133a050c0bb8209077204dc20b4107804202340578613101a22b449981b5038e23fc2d08a2b13e614140b1877e80cf023401081070242020c0ad8125005625ec411898104f22adc25f82d100ce255a015cb3504f20f440158952824b0f44014894e8243041c04688a311ea23dc17f81cb11cd041e010808d004602bc0ad81c7020e020c1a38111024226cc41881b500ea16844f9879082432cd417f82791432096c1e883c1047a2622088c63313ea14d421a861c820f0e0455283511346267c23689a4820712ec2a940ef91fa24ac49482ff039502360778193011a00dc1ff8023003e0b9a077c08d004600840ad80ef0206007c43840ef806e0ffc077833d02720444083881f104a0e944114107820e04841d485050a6a2cdc5bd82ff12ad04864a383a51291041e4c0894b020e2562088c96d103a250c4a7810785fe0e32024c193003e0f3c1e8887510d60f740244103803e21bc43b8879074a21ca046c15b011902ee4f7899d05f21eaa046c023006e023405d83ff01ef007c16340f58212050a05dc08d0046064c05d40ef81fa00dc0c38a3a817700dc1ff80fd02a2063c05d833d04520f444e789cb01ce261a046c08d0042008c01b83ff0326037c07780f3803e0bc2077c0d901cb007c14340df803e0eda06cc34514562914282821f13f1028e00f8886811b0084011803701460ffc04680d516120d1416440d587a2032e00f88908147054401b80fd031e0ffc05d833d011b0f440468b09130a26341d28988811b27244ee89d704f20bfc14d402382b6005a010c02302a20644031815b011a009401083cf0146032c1bf896081970f3c065837f132d032e1e7837f05961e9420988de811b008c046815b007e0f3c1e8848501630dfc4aa40a387c207cc57280a30c160a2c2528366811b008c010815b007e0f4424281fb06fe2a441b9407986fe085a03ac13704a1015e0bb808c8047032c242815b00ae0094176833502b6121402b802100460094058833d00f201d44ca89e9108226e446e84090f4501e6470899913da21144de84090f4d01d611083d1119620cc3c98079137d008e0a8807f032a07d40e081a3029a0904011803b07c2169403a842d051603641418227055e0e0c0df4057804212140ad803f00ae0f440fd89871522254202bc0d502b600fc1e881fb13aa015c4a940d582b6035401f40b180760f8412b825904da02c206ac3d103f603544c68a9112ad03561e881fb00ae22dc49f81ad12b1015e17f8a91117e263c02b82fa804b009448d40d185a205c2010c021019708144f9402180420f8401d80b301960a2c06c834f0505032e01d833904b20d5c22e40b3848207041ed8469032901fe1df823f00fe02cc01640bd85fe114a010c03b066a03f41a983e1069e00ec0588a8f04aa008c010818b02420f6a058c0d9055209040584075807601d40928258817703441e280ca807b102c0124039807a2422012c025030a00e2012c025007202ae04080618ace073c2648106804b00e401f8809123200a448480ab004a05543e2803f04fa12fc45481bd15ea02ec12f877c804b00e401f89190052242447d80ab101200fc4758025007e23ac54881a702ba02ec20f816501dd009601f8a9102a2069c05d825b04be1df4007807d00c200940d0806281770b6401f82e507be108c24e8b7f15920cf42cd822d041d02ae484803d122d026e08880bc81330fe40784093947e074a035c3f903a5012e47483f9086d00f61e68460807300fc01c82cd11f600f40358099007e0b343e2804b0326))) (q (q (ReplayFast.packedGroup 6 0x360ad8039001a02ec02a804905d9015601c800d017601540c980f680ab00e4024c3bb004100e600680bb00720b4c010839d020100e600680bb007204e40068039017601241534039801a02ec02a82cf0072008404e842e80ab00e400680bb021201242088083035e0f3c3d782b7089500360ad800d00460154056800d00aa008c02482ee80ab003403d8023007201540e98039001a008c03d805500420804535841101060fcc047c279166a0eca02ac04900aa064c07940558092015404183d100ff2624257898c80f700340118039072e0b24024c39d0041008e00b88fa801b056c0108039001a020c0248023004a01fc03d82f680ff0d1c319805313ea14d410d82bb04b60b44112811c80a70d1c00282d10b220aec12d85310aaa110a024c039001a020c011891712b606bc1e889b502121e7c024883c801b056c01180390042003402984270ca6009408e81510322023c04f806280a700840118025013a104408e400d922e00342138653073d003648b839f122e003417940238072008c03f80530042020c088807b005209ea03dc31b000a0b440ee85fd0885014e010805300f5027e21383df0942123c19e80050cbe0b440f082bb142e100a03dc15b00fe008c010805502a210441e783d1034a276413c82ff003e0a6c447833d00f5015604e8020801b12740028423006e0f7c1008109001a084c02a84430c4a03fc0b4814d03e206ec261409d82a21274211858d011e18fa03fc0230072008404f84270ca60e9c01c842f013e008c01c809c80a7054421383df0322064c04780630166128403f848f00a60d3204fc0230072027c01083df08e20e9c50d83cf0ad9027e01c842f004600e401083d108220f1c4e38423000a127417f82d104ea14bc29b85630a0e05b422a817309c101ee03d8a3a813b10440c980de80e70814573811c807300e4242802100e30814039403980e200e424280c7004208145738095879e0f4441c835902fa1e62039cae703a501c601c848500e6008410284cf00e101ce010848500e600e203dc18f011d01ce039820500e30f3c573805f87a2234a01cc48502b6008400b80388043055401080a502b600a402f80bb0272017c01480bb05a6017c01480bb161208a2032c34b0a06096c032405f80be020428b805f82aa017c0108145005202740388983028a25344da89bf068a07fc4198177158a05bc22581350a0a1e4c4fa807988de0922038c021028a01e44a7893f12b201c40fd809f103101e6010814500f202d430f80af038e07ec0ad814500f626144c48123131d01ee0a28111139201ec41a407982b600840a280790042051404a80b10362027c3fd801f088102c60a288d7010a039204ac145070227244e18085036220d444583cf02ee0c0405c89c502de271c2828535012a0ae204fc34502ee05bc28289f50a6a08ac125409d804202740f5802100be027404f80b111ce049422b81ca816302d402f80210ae2034408180e11209027e041808505d2020c0428369003e036422c409d920e23dc4908aa5003e1442032c003000e06d42e08065018101d600f887280bf055402f4071828a01a6042809e80bf01a401080750006001c0f98ae504de0a2c1b3838500e2017a03cc01f08f101d60058003000e07cc13780c5095901a607a802102b605140348075013a050c4a9893f116e25340d683cf0162255a03ac06901ea00840ad814500f2050c05e88bf0f160d2403a8826817b051405e837f04ba04dc07d40bd828a051c05e87790f261e6c0d68796817b051453b84f70aee02f44de89b90aca232a05eca7709ee15dc27c853509e6158c2258177028a20ec41b84e7017a09d4254833f064a066423d407980d200840a28143131e07ec548406981ea00840a2806900f2050c1e780b0813b0514001809d12b101e60348021010a03d40a280790286041c1e7837f0f31041e083813706fe03ea083c393130503ee0d88179158901e6010814501f601e2034c021010a051403480fb129a027e00f886a80d300840ad810701ea0514005800300d2050c04f878b088a1e4c3cd81310f2d027e0a2809f131a20ec0d88048813f051404f82f91311027e042814502ba222404f898282bb02140a28393010a05140d8801f089605dc3f6414381f60082090c01f10f1041e0108085028a032c07dc003013903d60ad806681df06c453b409585a20252065c0cb137d039e5778a7a81c30bfc13240d181de245a05dc017123102864c4893f131e18544c6409f8606176a04bc3d103fd02560a881910632018a033c017004900860aa8020809305dc22540218662012407380490042057c03389651036256c4a0834507a225340848787012a020c110805707f6281a04ac04900ce03440af406780420124033815f08a2025404180af0a92071c1108097013e211c41486d10d9a18cc53684eb13ea14d406080c314f2140c2fc837b072a0a7419182ad036e0be4203409f8142266c0bb826107720b6409b89bf02121ea204bc9e3107a01ec4c8409580420124033815f032602544238b091051025605a80bb012e03d407d810702120f441a2898302ee06c41d48a4503da1414280809f05b6137c2ba809501c211f2083c78d03da0b64208879281f721f43ba81ed02120b6444440f585f203d204bc99b112e05dc1d4850509be10444df82d9012e) (ReplayFast.packedGroup 6 0x3e201ac0350012009c01c8423064e2a945488083034e013c1e48005093a2dfc2458337022e11ac1ed4039815600a408e4035805200d4055818505d900d600480ab0052049c08e800505a22a440d3813b16fe0e4427c403384c60092013c0ab004e132400bc91d0052005a013c0ab040a0fac0134023859a2a84553805b0af10026004802305ea0024011894107da00cc2ad899680670f3c47d4023801203340e483ed012500260048023014a00ac47540238012008c034806f00ce00ca011c00900160fb401180278052033c08e402380161124510806f078e055c0058b13000e052425c814f059a008c0458105071d0026013800911d6012c0138009019a23aa004c0090057055c012400981360264040803d008200240a7801b00462182013c02b004e02041aa8201079e2b9c4b0403387a211244a740278056009c0008066805700ac030802b013600ac1f68a3f08920f1a015c029005600cc0638126806700ac1e888330fb226d43c9817701ae00cc18b8157052a26e413e859e80570f3c1f68043005600d402080e301d213241658189108626ec4f2813f11be0dc41fe4035805604741e88833006a020c0ab83f7006f04cc05f403582ee26d44db80b5068e0c4a015c0eb0239009e26482f6804706340ef4013801a0054011819b007e009c2148013010e007c32982f0804700ac0068013010e009c011402b802a0034161800d0026021c0448027056a00ac1218083003e0dd4091888680570054006842900260cac0438027003e0f8443f4023803e055443440138046004c00a8193004e03ca009c00d002a10a41d1800d002a009c0c9803f003e0f3c0098882804f003400a8027005500c608a80ec8057007c01580150326008c0148b0902aa0b9a015c023002a00a40c980d48047056c01f4015801a06140aa802b0486003400a80890106008c16680311282266c4cc82210872056c4ca40318056090c00680150112020c011803102b6021c01a801f10d100d6051834b036a00a401c4031801a005401182b506c50056015824300460034166803111f60b341e783d1132e00544c1403182b600c401b802b04860034041834b007e008c10383d1005200d201bc03f0046003401b83d105460e4a01cc3d1014100de0068159067a00fc011802b040e0a8c1e880359312107449f8279080100c601f800d004600ac12183cf07a226c400a898e80470554018802b04860034011808901060b3401a896312ca08841a5857b0952056c4af4035806200ac121800d00460224041808702b6048401a8505064100d64fa804500e900c60158243001a008c044842e8047056c0158023048600340188035059a0f3c1e88961002a253201ac031004600341e88029059a07fc5484031806200ac0118243001a0f3c1e8803704f200d40418039002a25645c58956807325fc5c5897c806f25e400a8952806b00dc01183d1005609e4014895912ae007c43580fd06a60cf40b340318056090c2178b09001a008c1e88207006a27cc01840358052275a018c00d0056008c166827900521e7409b8a910196069c1838a3a805700340c28035001a0b3415a802b0062264400f8494806300d4006802b0112020c0aa815b010e0b34552895b12de25b44b4804d10dd00ae0068035005623f41e783d11342004c4c2402b82b6055401a8029001a0b3401583a7006a00a400682cd005600c41e889c9138e26d44e18131111500c6006820713e600d4014800d059a00ac018833d02b210ba018c3d11392271c4e187950362039c0774015859a109415582eb0b2e0e6400a831f065a0cbc10a844707ea286a00ac2eb058200542128151031e018c251844d088e07840ed81e3007200c410883c2807303f40644035801a061401183cf00460f8400680350092003401c80350046056c0aa808701120f8416683d1025e00ec0fd888f034a047405c89da8073008c1f0800d006a00e4024c20709ca0dca01cc02302aa00e201dc3d1040e13944ec403987a2003401a803b007207ec548827a80770f441f0803b059a081c02c835d032e0f2c21280490239008e0ad8022807304bc006402b807e245a011c00d059a008601f8024801b0034010810f010100360aa800c802f0f34484400d82b6005c00680bb004600a416740238bae008200bc15b002e008c006802100560f3c2eb89968057005c011800d028a002c0108a6b005600e44c2807f010602141c94039804200ac0058a6b079e00e402a805f0bae26b202fc3df0ab6023a02ac5d7134100e61e7805e80570acc0384017801a008402a8017007200ac034c3cf0bae2582015c145001600840158953129e09e45358957166a01a445b402b8042002c53583df08e20f3c03d80950056207c257882280570d1c05a8177062600ac4be40958ada286a03dc3cf0106007c042800b14d6027443a4067899209ea00bc01711d50156006802100ce00e402a8073805210bc0a2800b010a20cc444817714d626f40f785e480ab00e400680670052007c0a28021154a0f3c0058a6b0106027402a405f803e002c53580030106021402f809d114208dc44f405f810a002c535809d113100e60068067004200e415980728073019c01082b3099200e202ac43f111d00e60a283cf0072012600f888e807305441e783eb001602140c7805f00c60254250814b0c15)) (q (ReplayFast.packedGroup 5 0x216a000c001000a011c00280090046005c1048001003a00fa011c005001200b43df8027001200143e480050012005c000803f00461f3c015817e8047001400480230f8e00b43df8017000200fc17f83cd14da1f3401d8082805b00040028157007d008e0008005007e00240ab87bf0046009e58487d0804700140008017007e0f9c102800905ad005e004800500521f0a002c009000a00a4187400580520024002801700460f443f287d3036200b42a5876901de13dc4fd8026804700140048029016d007608680f0802f0614002c3d1001200a400087d7003a055c3e9800516121f92002c0050fba005c3ed83cf00761f8200ec001005200243eb80050fba1f7c00e87db00461f941d2801f0fc6064c3dc4023800a008c3e9801f0f720f7c078849d0846064c0964023806e07a200ec02900121f5c10287b502ee005c3f2801d0fa606c41e7844b07c21f843b48a530c0207e200ec0290012008c0004017802e03c2002c7dd0f7a00143f2801d0fbe00b40ab87d2805b10f43de401d805a06b41e787db0fc60dfc3f040058fba00143ef81570fa604443ed820505f9001601687db040a00743e983cf0c661f8429a800514d60b4413a87e2805b007c13c87b9166a064c3f1401d8082063400e402b88ce1232013cb590f69008e099801d83ce0b5200bc423040a0d841d5801714d60ac200bc20507ce0f2a004c01d0003005c000800902be005c004802a802f002400b83d10052260a00bc009002e00a41b54017802e0024000802307a2009c0464023879e0f440758034802f0024011801707a2009e58480291299008e004802307a200a44194023804600240008177005a005c1e88157052a00e454481a707a200cc1a28027038602bc041816f03b6141433584eb00d900b601180090002005c013802c807300a44db402787a202d4014801b004d00d601489ba806700a44da402d810615240d980570a0a13ac4fa8a0701860db43cf4027919605ec4444023840a0024000801700522c241e8811d129a0e6c0ab814f096626f409584a907a20d04419817700361944444811b03be050432b401780120004046400981020b3420a81cf047214ec05480a7005a0f64063816a8003002400088fb00d6000400480cd11f50006004800105de0024000820115ce02b2000c3f90012074c00082430842008a000c009072e002400081d2801300240558027006a005c01c8033123100e648b803900a622a401dc00505a20f9420d815306121894048825b067a0dba01cc9170f8a246c1ef827d080a04d409480dd09e6096c2a783d70c49005e0558017006b009c0558009006a175c039842f0112) (q (ReplayFast.packedGroup 4 0xbc444400f859a0a5a006c02b0039000e00185fe8017000c19a4007805a000e01c8007000614ac166803d0041001e08c8037007204640098007059a002c42340078232009401c80890046090c04183d1001a0464000801300720b34003881b106600bc4218161001e1daa011c1190002004c01c82cd07a2001c4198023107900361e8803e80170f44003c00d007e00ec020802f02ee02241668119001600940008015006610a4110800701060f2c0b7850509d6010c018840e808705dc2098a0707e20d2c4b2403b82ee02241668119001600ec46580150066009421489bf129a0f2c02b841307c214142808793136a13ac4fa84f500c900fe006803f059a260c020c119002500fe08c8013005e0b34056400d82320032002c013000900260048014807b0054161800c800f000c00382b3004607da01dc0030a56004a01cc595001900de0c2800c806b0f7c5be403394d60052017c01905d605c400a402387c209a4118829100a201dc11d8022805b27cc10380268057053c09e83e301b6044c08f402384d2008a013c10b0019009608c801c801f01f4007802f069606d402e80d30182067427481350a4a01e2011c2e3042900760aa80008027004c0004015802a000200bc119000100360068000801310a4166820715e60092002c85f059a) (ReplayFast.packedGroup 3 0x27003a000c166810b002a064c00082f48007000c08c802f059a00540098193000202b2001c0030032004a001c01900110006002801f0216000c00782cd0002001c3be4003830a0b3400b800d0016256c4b2800f11d60014103801b0faa004400188b904420d2c21d80191299002e00782cd001a005c475800500361f54008800a802f2c2400782cd0651003e00b81770052003a00bc02900420b34011844b002e0f4400387928047008c014800d059a025a011c03500520b3408e4021801a0b341e7802112c10016085801d056a001200ec10b0025001600282cd003900861e8802f129900761e783d1112a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19027 : (runProg 6 (evenMask 217) (s19027,get4 s19027 0) p19027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h68 h74 h83 h89 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u84 := (R u116 (R u83 (R u68 Z1025 68) 83) 116)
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
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u87 := (R (R (R u83 (R (R Z985 u67 67) u81 81) 83) u84 84) u115 115)
  have u91 := (R (R (R u83 (R (R Z986 u67 67) u81 81) 83) u84 84) u115 115)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u95 := (R u96 (R u91 (R u87 Z1603 87) 91) 96)
  have good : Claims4 f s19027 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7199 u74 74),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u118 (R Z2781 u114 114) 118),Z5101⟩,⟨⟨(R u68 Z392 68),(R Z7349 u89 89),(R u68 Z392 68),(R u68 Z392 68)⟩,Z2004,Z3132,Z5746⟩,⟨⟨(R Z773 u95 95),(R Z7518 u89 89),(R Z773 u95 95),(R Z773 u95 95)⟩,Z2204,Z3557,Z6318⟩,⟨⟨Z1348,Z7687,Z1348,Z1348⟩,(R u112 Z2376 112),Z3875,Z6956⟩⟩,⟨⟨⟨(R u68 Z178 68),(R Z7235 u74 74),(R u68 Z178 68),(R u68 Z178 68)⟩,(R (R Z1786 u33 33) u51 51),(R u113 Z2921 113),Z5173⟩,⟨⟨(R u3 Z530 3),Z7395,(R u3 Z530 3),(R u3 Z530 3)⟩,(R u48 Z2050 48),(R u118 Z3193 118),Z6076⟩,⟨⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z7538,(R (R (R Z932 u81 81) u84 84) u114 114),(R (R (R Z932 u81 81) u84 84) u114 114)⟩,Z2241,Z3663,Z6400⟩,⟨⟨(R u96 (R u91 Z1445 91) 96),(R Z7709 u89 89),(R u96 (R u91 Z1445 91) 96),(R u96 (R u91 Z1445 91) 96)⟩,(R u112 Z2432 112),Z4536,Z7002⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7261 u74 74),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u116 (R u68 Z1864 68) 116),Z2985,Z5265⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7435 u89 89),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z2116,(R u48 (R u32 Z3284 32) 48),(R Z6174 u74 74)⟩,⟨⟨(R u118 Z1130 118),(R Z7634 u89 89),(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z2305,Z3758,Z6538⟩,⟨⟨(R (R Z1514 u89 89) u95 95),Z7741,(R (R Z1514 u89 89) u95 95),(R (R Z1514 u89 89) u95 95)⟩,(R u112 Z2483 112),Z4812,(R Z7084 u89 89)⟩⟩,⟨⟨⟨Z296,Z7316,Z296,Z296⟩,(R Z1948 u54 54),(R u91 Z3041 91),Z5601⟩,⟨⟨Z695,Z7459,Z695,Z695⟩,Z2162,Z3434,(R Z6250 u89 89)⟩,⟨⟨(R u32 Z1218 32),Z7657,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2341,Z3832,Z6650⟩,⟨⟨(R u96 Z1556 96),Z7773,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u118 (R u113 Z2713 113) 118),Z5007,Z7134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7206 u74 74),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1712,(R u118 (R Z2786 u114 114) 118),Z5122⟩,⟨⟨(R u65 Z450 65),Z7353,(R u65 Z450 65),(R u65 Z450 65)⟩,Z2016,Z3152,Z6030⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7522,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2217,Z3564,Z6338⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z7693 u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u112 Z2386 112),Z3880,Z6979⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z7239 u74 74) u89 89),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,(R (R Z1815 u67 67) u115 115),(R u113 Z2933 113),Z5186⟩,⟨⟨(R u91 Z554 91),Z7402,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u112 Z2065 112),Z3222,Z6106⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u23 23) u53 53),Z7544,(R (R (R (R Z1065 u5 5) u17 17) u23 23) u53 53),(R (R (R (R Z1065 u5 5) u17 17) u23 23) u53 53)⟩,(R u48 Z2261 48),Z3670,Z6462⟩,⟨⟨Z1471,(R Z7715 u89 89),Z1471,Z1471⟩,(R u112 Z2436 112),Z4736,Z7008⟩⟩,⟨⟨⟨Z263,(R Z7265 u74 74),Z263,Z263⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z2994 u114 114),Z5303⟩,⟨⟨Z665,(R Z7442 u89 89),Z665,Z665⟩,Z2131,(R u112 (R u96 Z3310 96) 112),(R (R Z6190 u74 74) u89 89)⟩,⟨⟨(R u118 Z1140 118),(R Z7641 u89 89),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2314,Z3762,Z6566⟩,⟨⟨(R u32 Z1520 32),Z7747,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2516 113),Z4854,Z7088⟩⟩,⟨⟨⟨Z300,(R Z7332 u89 89),Z300,Z300⟩,(R u118 Z1956 118),(R u116 Z3086 116),Z5626⟩,⟨⟨(R Z718 u74 74),Z7502,(R Z718 u74 74),(R Z718 u74 74)⟩,Z2168,Z3446,Z6266⟩,⟨⟨(R u96 Z1242 96),Z7663,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2345,Z3860,Z6891⟩,⟨⟨(R u96 Z1560 96),Z7793,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2720 113),Z5064,(R Z7176 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7212 u74 74),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1751,(R u87 Z2833 87),Z5143⟩,⟨⟨Z475,Z7361,Z475,Z475⟩,Z2024,Z3157,Z6046⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7528,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2229,Z3617,(R Z6358 u89 89)⟩,⟨⟨(R u91 (R u83 Z1395 83) 91),(R Z7697 u89 89),(R u91 (R u83 Z1395 83) 91),(R u91 (R u83 Z1395 83) 91)⟩,(R u48 Z2404 48),Z4124,(R Z6990 u89 89)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7246 u74 74) u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1846,(R u50 Z2957 50),Z5217⟩,⟨⟨(R u68 Z600 68),Z7408,(R u68 Z600 68),(R u68 Z600 68)⟩,(R u112 Z2073 112),Z3258,(R Z6126 u89 89)⟩,⟨⟨(R u87 Z1083 87),Z7550,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u112 Z2275 112),Z3701,(R Z6494 u89 89)⟩,⟨⟨Z1484,(R Z7731 u89 89),Z1484,Z1484⟩,(R u112 Z2472 112),Z4760,Z7020⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z7293,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1918,Z2999,(R Z5351 u84 84)⟩,⟨⟨Z670,Z7449,Z670,Z670⟩,Z2136,Z3335,(R Z6199 u74 74)⟩,⟨⟨(R u87 (R u83 Z1180 83) 87),Z7645,(R u87 (R u83 Z1180 83) 87),(R u87 (R u83 Z1180 83) 87)⟩,Z2331,Z3822,Z6590⟩,⟨⟨(R u32 Z1531 32),Z7753,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u50 (R u49 Z2532 49) 50),Z4906,Z7094⟩⟩,⟨⟨⟨(R u87 Z336 87),Z7336,(R u87 Z336 87),(R u87 Z336 87)⟩,Z1968,Z3105,Z5720⟩,⟨⟨Z735,Z7508,Z735,Z735⟩,Z2183,Z3512,Z6290⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u27 27) u57 57),Z7669,(R (R (R (R Z1280 u9 9) u17 17) u27 27) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u27 27) u57 57)⟩,(R u48 Z2350 48),Z3866,(R Z6921 u89 89)⟩,⟨(R u32 Z1582 32),(R u118 Z2763 118),Z5070,(R Z7184 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7228 u74 74),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1762 u114 114),(R (R Z2866 u52 52) u54 54),Z5147⟩,⟨⟨Z512,Z7374,Z512,Z512⟩,Z2028,(R Z3182 u54 54),Z6062⟩,⟨⟨Z883,Z7532,Z883,Z883⟩,Z2236,Z3632,Z6370⟩,⟨⟨(R u32 Z1426 32),(R Z7703 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2428 112),Z4212,Z6998⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7254 u74 74),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u116 (R u68 Z1854 68) 116),(R u50 Z2964 50),Z5259⟩,⟨⟨Z622,Z7425,Z622,Z622⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z3262 u95 95),Z6142⟩,⟨⟨(R Z1119 u54 54),Z7564,(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R u112 Z2285 112),Z3710,(R Z6518 u89 89)⟩,⟨⟨Z1501,Z7737,Z1501,Z1501⟩,(R u112 Z2477 112),Z4769,Z7058⟩⟩,⟨⟨⟨Z291,Z7310,Z291,Z291⟩,Z1923,Z3026,Z5455⟩,⟨⟨Z678,Z7453,Z678,Z678⟩,Z2145,Z3376,(R Z6230 u74 74)⟩,⟨⟨(R u87 Z1190 87),Z7651,(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2337,Z3827,Z6618⟩,⟨⟨(R u32 Z1535 32),Z7766,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 (R (R (R Z2677 u84 84) u114 114) u115 115) 116),Z4926,Z7128⟩⟩,⟨⟨⟨(R Z378 u4 4),Z7342,(R Z378 u4 4),(R Z378 u4 4)⟩,Z1989,Z3121,Z5733⟩,⟨⟨Z748,(R Z7512 u89 89),Z748,Z748⟩,(R Z2187 u74 74),Z3524,Z6302⟩,⟨⟨Z1316,Z7682,Z1316,Z1316⟩,(R u48 Z2362 48),Z3871,Z6936⟩,⟨(R u96 Z1652 96),(R u118 Z2774 118),Z5091,(R (R Z7191 u74 74) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7203 u74 74),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u118 (R Z2782 u114 114) 118),Z5116⟩,⟨⟨Z403,(R Z7350 u89 89),Z403,Z403⟩,Z2007,Z3141,Z5791⟩,⟨⟨(R Z774 u95 95),(R Z7519 u89 89),(R Z774 u95 95),(R Z774 u95 95)⟩,Z2205,Z3559,Z6322⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z7688 u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u112 Z2377 112),Z3876,Z6957⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z7236 u74 74),(R u68 Z180 68),(R u68 Z180 68)⟩,Z1796,(R u113 Z2924 113),Z5183⟩,⟨⟨(R u91 Z541 91),Z7399,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u112 Z2058 112),(R u118 Z3202 118),Z6090⟩,⟨⟨(R (R (R Z933 u81 81) u84 84) u114 114),Z7539,(R (R (R Z933 u81 81) u84 84) u114 114),(R (R (R Z933 u81 81) u84 84) u114 114)⟩,(R u48 Z2243 48),Z3665,(R Z6450 u89 89)⟩,⟨⟨(R u96 (R u91 Z1446 91) 96),(R Z7710 u89 89),(R u96 (R u91 Z1446 91) 96),(R u96 (R u91 Z1446 91) 96)⟩,(R u112 Z2433 112),Z4632,Z7005⟩⟩,⟨⟨⟨Z247,(R Z7262 u74 74),Z247,Z247⟩,Z1871,Z2988,Z5266⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7436 u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z2121,(R u112 (R u96 Z3300 96) 112),(R Z6178 u74 74)⟩,⟨⟨(R u118 Z1131 118),(R Z7635 u89 89),(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z2311,Z3759,Z6542⟩,⟨⟨(R (R Z1515 u89 89) u95 95),Z7744,(R (R Z1515 u89 89) u95 95),(R (R Z1515 u89 89) u95 95)⟩,(R u112 Z2485 112),Z4831,Z7085⟩⟩,⟨⟨⟨Z297,Z7317,Z297,Z297⟩,Z1951,Z3052,Z5602⟩,⟨⟨Z697,Z7460,Z697,Z697⟩,Z2164,Z3437,Z6254⟩,⟨⟨(R u32 Z1221 32),Z7658,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2342,Z3852,Z6690⟩,⟨⟨(R u96 Z1557 96),Z7775,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u118 (R u113 Z2714 113) 118),Z5058,Z7135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7207 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 Z1724 50),Z2787,Z5139⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z7354,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z2018,Z3153,(R Z6034 u74 74)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7523,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2219,Z3613,Z6342⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z7694 u89 89),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u112 Z2387 112),Z3881,(R Z6982 u89 89)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R Z7240 u74 74) u89 89),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,(R (R Z1817 u67 67) u115 115),(R u113 Z2936 113),(R Z5203 u84 84)⟩,⟨⟨(R Z560 u67 67),Z7403,(R Z560 u67 67),(R Z560 u67 67)⟩,(R u112 Z2067 112),Z3225,Z6110⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7545,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R u112 Z2269 112),Z3672,Z6466⟩,⟨⟨Z1476,(R Z7717 u89 89),Z1476,Z1476⟩,(R u48 Z2457 48),Z4742,Z7009⟩⟩,⟨⟨⟨Z267,(R Z7274 u74 74),Z267,Z267⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z2996 u114 114),Z5304⟩,⟨⟨Z666,Z7444,Z666,Z666⟩,Z2133,Z3320,(R Z6194 u74 74)⟩,⟨⟨(R u118 Z1141 118),(R Z7642 u89 89),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2315,Z3763,Z6570⟩,⟨⟨(R u32 Z1521 32),Z7750,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z4878,Z7091⟩⟩,⟨⟨⟨(R u3 Z305 3),Z7333,(R u3 Z305 3),(R u3 Z305 3)⟩,Z1957,(R u116 Z3092 116),Z5627⟩,⟨⟨(R Z719 u74 74),Z7503,(R Z719 u74 74),(R Z719 u74 74)⟩,Z2170,Z3447,Z6278⟩,⟨⟨(R u96 Z1247 96),Z7664,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2346,Z3861,(R Z6908 u74 74)⟩,⟨⟨(R u96 Z1561 96),Z7795,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2724 113),Z5066,(R (R Z7177 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7213 u74 74),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1756,(R Z2834 u115 115),Z5144⟩,⟨⟨Z478,Z7362,Z478,Z478⟩,Z2025,Z3158,Z6048⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7529,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2230,Z3618,Z6362⟩,⟨⟨(R u91 (R u83 Z1406 83) 91),(R Z7698 u89 89),(R u91 (R u83 Z1406 83) 91),(R u91 (R u83 Z1406 83) 91)⟩,(R u48 Z2405 48),Z4148,Z6992⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7248 u74 74),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u116 Z1847 116),Z2959,Z5236⟩,⟨⟨(R Z614 u74 74),Z7409,(R Z614 u74 74),(R Z614 u74 74)⟩,(R u112 Z2076 112),(R Z3259 u95 95),Z6130⟩,⟨⟨(R Z1093 u81 81),Z7551,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u112 Z2279 112),Z3703,(R Z6498 u89 89)⟩,⟨⟨Z1485,(R Z7732 u89 89),Z1485,Z1485⟩,(R u112 Z2473 112),Z4761,(R Z7039 u74 74)⟩⟩,⟨⟨⟨Z277,Z7297,Z277,Z277⟩,Z1919,(R (R Z3020 u51 51) u57 57),(R Z5368 u84 84)⟩,⟨⟨Z671,Z7450,Z671,Z671⟩,Z2138,Z3337,(R Z6206 u74 74)⟩,⟨⟨(R u87 (R u83 Z1181 83) 87),Z7648,(R u87 (R u83 Z1181 83) 87),(R u87 (R u83 Z1181 83) 87)⟩,Z2332,Z3823,Z6598⟩,⟨⟨(R u32 Z1532 32),Z7763,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u116 Z2671 116),Z4910,Z7108⟩⟩,⟨⟨⟨(R u87 Z346 87),Z7339,(R u87 Z346 87),(R u87 Z346 87)⟩,(R u118 Z1969 118),Z3108,Z5723⟩,⟨⟨Z737,Z7509,Z737,Z737⟩,(R Z2184 u74 74),Z3519,Z6293⟩,⟨⟨Z1307,Z7670,Z1307,Z1307⟩,(R u48 Z2351 48),Z3868,Z6922⟩,⟨(R u32 Z1642 32),(R u118 Z2764 118),Z5071,(R Z7185 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z7229 u74 74),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,(R Z1763 u114 114),(R u118 (R u116 Z2867 116) 118),Z5160⟩,⟨⟨(R u3 Z517 3),Z7376,(R u3 Z517 3),(R u3 Z517 3)⟩,Z2029,(R Z3184 u54 54),Z6066⟩,⟨⟨(R u50 Z896 50),Z7535,(R u50 Z896 50),(R u50 Z896 50)⟩,Z2238,Z3644,Z6374⟩,⟨⟨(R u32 Z1430 32),(R Z7704 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2429 112),Z4224,Z6999⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7255 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u116 Z1858 116),Z2965,Z5261⟩,⟨⟨Z628,Z7426,Z628,Z628⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u48 (R u32 Z3274 32) 48),Z6158⟩,⟨⟨Z1127,Z7565,Z1127,Z1127⟩,(R u112 Z2287 112),Z3715,(R Z6522 u89 89)⟩,⟨⟨Z1502,Z7738,Z1502,Z1502⟩,(R u112 Z2478 112),Z4773,Z7068⟩⟩,⟨⟨⟨Z292,Z7311,Z292,Z292⟩,Z1924,(R u91 Z3032 91),Z5459⟩,⟨⟨Z679,Z7454,Z679,Z679⟩,Z2146,Z3378,Z6234⟩,⟨⟨(R u87 (R u83 Z1193 83) 87),Z7652,(R u87 (R u83 Z1193 83) 87),(R u87 (R u83 Z1193 83) 87)⟩,Z2338,Z3829,Z6622⟩,⟨⟨(R u96 Z1546 96),Z7767,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u116 (R (R (R Z2678 u84 84) u114 114) u115 115) 116),Z4932,Z7129⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z7343 u89 89),(R Z379 u4 4),(R Z379 u4 4)⟩,Z1990,(R (R Z3127 u53 53) u57 57),Z5743⟩,⟨⟨Z749,(R Z7513 u89 89),Z749,Z749⟩,(R Z2188 u74 74),Z3525,(R Z6306 u89 89)⟩,⟨⟨Z1317,Z7683,Z1317,Z1317⟩,(R u48 Z2363 48),Z3872,Z6947⟩,⟨(R u96 Z1653 96),(R u118 Z2775 118),Z5095,(R Z7192 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7204 u74 74) u89 89),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u113 (R u65 Z1704 65) 113),(R u118 (R Z2783 u114 114) 118),Z5119⟩,⟨⟨(R u65 Z443 65),(R Z7351 u89 89),(R u65 Z443 65),(R u65 Z443 65)⟩,Z2014,Z3150,Z5830⟩,⟨⟨(R Z775 u95 95),(R Z7520 u89 89),(R Z775 u95 95),(R Z775 u95 95)⟩,Z2209,Z3560,Z6324⟩,⟨⟨(R Z1355 u89 89),(R Z7689 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2378 112),Z3877,Z6958⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R Z7237 u74 74),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,(R Z1812 u115 115),(R u113 Z2927 113),Z5184⟩,⟨⟨Z542,(R Z7400 u89 89),Z542,Z542⟩,(R u112 Z2061 112),(R u118 Z3204 118),Z6098⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z7542,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R u48 Z2254 48),Z3666,Z6454⟩,⟨⟨(R u96 Z1452 96),(R Z7711 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2434 112),Z4656,Z7006⟩⟩,⟨⟨⟨Z261,(R Z7263 u74 74),Z261,Z261⟩,(R (R Z1892 u33 33) u53 53),Z2991,Z5267⟩,⟨⟨Z651,(R Z7440 u89 89),Z651,Z651⟩,Z2122,(R u112 (R u96 Z3306 96) 112),(R Z6186 u74 74)⟩,⟨⟨(R u118 Z1134 118),(R Z7636 u89 89),(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2312,Z3760,Z6554⟩,⟨⟨(R Z1516 u95 95),Z7745,(R Z1516 u95 95),(R Z1516 u95 95)⟩,(R u112 Z2487 112),Z4850,Z7086⟩⟩,⟨⟨⟨Z298,Z7318,Z298,Z298⟩,(R u118 Z1953 118),(R Z3078 u52 52),Z5603⟩,⟨⟨Z706,Z7486,Z706,Z706⟩,Z2165,Z3439,Z6258⟩,⟨⟨(R u96 (R u87 Z1229 87) 96),Z7659,(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,Z2343,Z3854,Z6702⟩,⟨⟨(R u96 Z1558 96),Z7779,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2718 113),Z5060,Z7136⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R Z7208 u74 74),(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,(R u50 Z1729 50),(R (R (R Z2810 u23 23) u51 51) u53 53),Z5141⟩,⟨⟨Z471,Z7355,Z471,Z471⟩,Z2019,Z3155,Z6038⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7524,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2224,Z3615,Z6346⟩,⟨⟨(R Z1359 u74 74),(R Z7695 u89 89),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2389 112),Z3882,(R Z6983 u89 89)⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R Z7241 u74 74) u89 89),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,Z1818,(R Z2942 u89 89),Z5211⟩,⟨⟨Z588,Z7404,Z588,Z588⟩,(R u112 Z2070 112),Z3234,Z6114⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u23 23) u53 53),Z7548,(R (R (R (R Z1068 u5 5) u17 17) u23 23) u53 53),(R (R (R (R Z1068 u5 5) u17 17) u23 23) u53 53)⟩,(R u112 Z2273 112),Z3697,Z6482⟩,⟨⟨Z1477,(R Z7727 u89 89),Z1477,Z1477⟩,(R u48 Z2458 48),Z4751,Z7018⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z7275 u74 74),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1899,(R Z2997 u114 114),Z5305⟩,⟨⟨Z667,Z7445,Z667,Z667⟩,Z2134,Z3328,(R Z6197 u74 74)⟩,⟨⟨Z1142,Z7643,Z1142,Z1142⟩,Z2326,Z3764,Z6574⟩,⟨⟨(R u32 Z1522 32),Z7751,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u50 (R u49 Z2530 49) 50),Z4882,Z7092⟩⟩,⟨⟨⟨(R u3 Z318 3),Z7334,(R u3 Z318 3),(R u3 Z318 3)⟩,(R u118 Z1958 118),(R u116 Z3093 116),Z5633⟩,⟨⟨(R Z720 u74 74),Z7504,(R Z720 u74 74),(R Z720 u74 74)⟩,Z2176,Z3456,Z6282⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u27 27) u57 57),Z7665,(R (R (R (R Z1278 u9 9) u17 17) u27 27) u57 57),(R (R (R (R Z1278 u9 9) u17 17) u27 27) u57 57)⟩,Z2347,Z3862,(R Z6910 u74 74)⟩,⟨⟨(R u32 Z1575 32),Z7796,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2725 113),Z5068,(R Z7178 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7214 u74 74),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1759 u114 114),Z2840,Z5145⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z7367,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,Z2026,(R Z3179 u54 54),Z6054⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7530,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2231,Z3619,Z6364⟩,⟨⟨(R (R u91 (R Z1409 u89 89) 91) u95 95),(R Z7701 u89 89),(R (R u91 (R Z1409 u89 89) 91) u95 95),(R (R u91 (R Z1409 u89 89) 91) u95 95)⟩,(R u48 Z2410 48),Z4160,Z6993⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7249 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u68 Z1848 68),(R u50 Z2961 50),Z5240⟩,⟨⟨Z618,Z7410,Z618,Z618⟩,Z2083,(R Z3260 u95 95),Z6134⟩,⟨⟨Z1095,Z7561,Z1095,Z1095⟩,(R u112 Z2280 112),Z3704,(R Z6502 u89 89)⟩,⟨⟨Z1486,Z7733,Z1486,Z1486⟩,(R u112 Z2474 112),Z4763,(R Z7043 u74 74)⟩⟩,⟨⟨⟨Z283,Z7308,Z283,Z283⟩,Z1920,(R (R (R Z3023 u27 27) u51 51) u57 57),Z5436⟩,⟨⟨Z676,Z7451,Z676,Z676⟩,Z2141,Z3339,(R Z6222 u74 74)⟩,⟨⟨(R u87 (R u83 Z1186 83) 87),Z7649,(R u87 (R u83 Z1186 83) 87),(R u87 (R u83 Z1186 83) 87)⟩,Z2335,Z3824,Z6602⟩,⟨⟨(R u32 Z1533 32),Z7764,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4912,Z7109⟩⟩,⟨⟨⟨(R Z348 u67 67),Z7340,(R Z348 u67 67),(R Z348 u67 67)⟩,Z1972,Z3109,Z5727⟩,⟨⟨Z739,Z7510,Z739,Z739⟩,(R Z2185 u74 74),Z3521,Z6294⟩,⟨⟨Z1310,Z7671,Z1310,Z1310⟩,(R u48 Z2352 48),Z3869,Z6923⟩,⟨(R u96 Z1648 96),(R u118 Z2768 118),Z5072,(R Z7188 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z7230 u74 74),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,Z1765,(R u118 (R u116 Z2878 116) 118),Z5167⟩,⟨⟨Z519,Z7382,Z519,Z519⟩,(R u48 Z2032 48),(R u118 Z3189 118),Z6070⟩,⟨⟨(R u50 Z901 50),Z7536,(R u50 Z901 50),(R u50 Z901 50)⟩,Z2239,Z3647,Z6390⟩,⟨⟨(R u32 Z1432 32),(R Z7705 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2430 112),Z4236,Z7000⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7257 u74 74),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u116 (R u68 Z1860 68) 116),Z2976,Z5263⟩,⟨⟨Z634,Z7430,Z634,Z634⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u48 (R u32 Z3280 32) 48),Z6166⟩,⟨⟨(R u118 Z1128 118),Z7566,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z2295,Z3716,(R Z6530 u89 89)⟩,⟨⟨Z1512,Z7739,Z1512,Z1512⟩,(R u112 Z2480 112),Z4775,Z7072⟩⟩,⟨⟨⟨Z294,Z7312,Z294,Z294⟩,Z1925,(R u91 Z3035 91),Z5483⟩,⟨⟨Z680,Z7457,Z680,Z680⟩,Z2156,Z3397,Z6238⟩,⟨⟨(R (R u87 Z1198 87) u95 95),Z7653,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,Z2339,Z3830,Z6626⟩,⟨⟨(R u96 Z1547 96),Z7768,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u118 (R u113 Z2708 113) 118),Z4957,Z7130⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z7344 u89 89),(R u68 Z380 68),(R u68 Z380 68)⟩,Z1993,(R (R Z3130 u53 53) u57 57),Z5744⟩,⟨⟨Z761,(R Z7514 u89 89),Z761,Z761⟩,Z2189,Z3531,Z6310⟩,⟨⟨Z1327,Z7685,Z1327,Z1327⟩,(R u48 Z2364 48),Z3873,Z6950⟩,⟨(R u96 Z1655 96),(R u118 Z2776 118),Z5097,(R Z7194 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z7205 u74 74),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u118 (R Z2785 u114 114) 118),Z5120⟩,⟨⟨(R u65 Z447 65),(R Z7352 u89 89),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2015,Z3151,Z5831⟩,⟨⟨Z777,(R Z7521 u89 89),Z777,Z777⟩,Z2214,Z3561,Z6334⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7690 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u112 Z2385 112),Z3878,Z6973⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R (R Z7238 u74 74) u89 89),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,(R (R Z1814 u67 67) u115 115),(R u113 Z2930 113),Z5185⟩,⟨⟨(R u91 Z548 91),Z7401,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u112 Z2064 112),Z3207,(R Z6102 u74 74)⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z7543,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,(R u48 Z2255 48),Z3668,Z6458⟩,⟨⟨Z1466,(R Z7714 u89 89),Z1466,Z1466⟩,(R u112 Z2435 112),Z4733,Z7007⟩⟩,⟨⟨⟨Z262,(R Z7264 u74 74),Z262,Z262⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z2993 u114 114),Z5280⟩,⟨⟨Z653,(R Z7441 u89 89),Z653,Z653⟩,Z2128,(R u112 (R u96 Z3309 96) 112),(R Z6188 u74 74)⟩,⟨⟨(R u118 Z1137 118),(R Z7639 u89 89),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2313,Z3761,Z6558⟩,⟨⟨(R (R Z1518 u89 89) u95 95),Z7746,(R (R Z1518 u89 89) u95 95),(R (R Z1518 u89 89) u95 95)⟩,(R u113 Z2515 113),Z4852,Z7087⟩⟩,⟨⟨⟨Z299,Z7319,Z299,Z299⟩,Z1955,(R u116 Z3080 116),Z5607⟩,⟨⟨Z707,(R Z7501 u89 89),Z707,Z707⟩,Z2167,Z3445,Z6262⟩,⟨⟨(R u96 (R u87 Z1235 87) 96),Z7660,(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,Z2344,Z3859,Z6706⟩,⟨⟨(R u96 Z1559 96),Z7781,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2719 113),Z5062,(R Z7174 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7211 u74 74),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R Z1734 u2 2) u33 33),(R (R (R Z2813 u23 23) u51 51) u53 53),Z5142⟩,⟨⟨Z472,Z7359,Z472,Z472⟩,Z2021,Z3156,Z6042⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7527,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2228,Z3616,Z6354⟩,⟨⟨(R u91 (R u83 Z1394 83) 91),(R Z7696 u89 89),(R u91 (R u83 Z1394 83) 91),(R u91 (R u83 Z1394 83) 91)⟩,(R u112 Z2390 112),Z3884,(R Z6985 u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7245 u74 74) u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1845,Z2946,Z5213⟩,⟨⟨(R Z591 u4 4),Z7407,(R Z591 u4 4),(R Z591 u4 4)⟩,(R u112 Z2071 112),Z3248,Z6122⟩,⟨⟨(R u87 Z1070 87),Z7549,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u112 Z2274 112),Z3699,Z6490⟩,⟨⟨Z1483,(R Z7730 u89 89),Z1483,Z1483⟩,(R u48 Z2471 48),Z4757,Z7019⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7276 u74 74),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1905,(R Z2998 u114 114),Z5306⟩,⟨⟨Z668,Z7446,Z668,Z668⟩,Z2135,Z3333,(R Z6198 u74 74)⟩,⟨⟨(R u87 (R u83 Z1175 83) 87),Z7644,(R u87 (R u83 Z1175 83) 87),(R u87 (R u83 Z1175 83) 87)⟩,Z2330,Z3820,Z6586⟩,⟨⟨(R u32 Z1523 32),Z7752,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u50 (R u49 Z2531 49) 50),Z4904,Z7093⟩⟩,⟨⟨⟨(R u87 Z329 87),Z7335,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u118 Z1960 118),Z3101,Z5718⟩,⟨⟨(R Z723 u74 74),Z7505,(R Z723 u74 74),(R Z723 u74 74)⟩,Z2179,Z3460,Z6286⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7666,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2349 48),Z3863,Z6918⟩,⟨⟨(R u32 Z1576 32),Z7802,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2726 113),Z5069,(R Z7180 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z7227 u74 74) u89 89),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1761 u114 114),(R Z2865 u52 52),Z5146⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z7369,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z2027,(R Z3180 u54 54),(R Z6058 u89 89)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7531,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2232,Z3620,Z6366⟩,⟨⟨(R u32 Z1425 32),(R Z7702 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2411 48),Z4172,Z6997⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7253 u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u116 Z1852 116),(R u50 Z2963 50),Z5242⟩,⟨⟨Z621,Z7424,Z621,Z621⟩,(R (R Z2105 u9 9) u33 33),(R Z3261 u95 95),Z6138⟩,⟨⟨Z1101,Z7563,Z1101,Z1101⟩,(R u112 Z2281 112),Z3706,(R Z6506 u89 89)⟩,⟨⟨Z1500,Z7734,Z1500,Z1500⟩,(R u112 Z2476 112),Z4767,Z7054⟩⟩,⟨⟨⟨Z290,(R Z7309 u89 89),Z290,Z290⟩,Z1922,(R (R (R Z3025 u27 27) u51 51) u57 57),Z5442⟩,⟨⟨Z677,Z7452,Z677,Z677⟩,Z2144,Z3372,(R Z6226 u74 74)⟩,⟨⟨(R u87 (R u83 Z1187 83) 87),Z7650,(R u87 (R u83 Z1187 83) 87),(R u87 (R u83 Z1187 83) 87)⟩,Z2336,Z3825,Z6614⟩,⟨⟨(R u32 Z1534 32),Z7765,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u116 (R (R (R Z2676 u84 84) u114 114) u115 115) 116),Z4916,(R Z7118 u89 89)⟩⟩,⟨⟨⟨Z377,Z7341,Z377,Z377⟩,Z1977,Z3115,Z5731⟩,⟨⟨Z740,Z7511,Z740,Z740⟩,(R Z2186 u74 74),Z3522,Z6295⟩,⟨⟨Z1315,Z7672,Z1315,Z1315⟩,(R u48 Z2359 48),Z3870,Z6924⟩,⟨(R u96 Z1650 96),(R u118 Z2770 118),Z5089,(R Z7190 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z7234 u74 74),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,(R u3 Z1783 3),(R u118 (R u116 Z2879 116) 118),Z5171⟩,⟨⟨(R u3 Z521 3),Z7392,(R u3 Z521 3),(R u3 Z521 3)⟩,(R u48 Z2045 48),Z3191,Z6074⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u114 114),Z7537,(R (R (R Z931 u81 81) u84 84) u114 114),(R (R (R Z931 u81 81) u84 84) u114 114)⟩,Z2240,Z3661,Z6398⟩,⟨⟨(R u96 (R u91 Z1440 91) 96),(R Z7708 u89 89),(R u96 (R u91 Z1440 91) 96),(R u96 (R u91 Z1440 91) 96)⟩,(R u112 Z2431 112),Z4440,Z7001⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7258 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u116 (R u68 Z1863 68) 116),Z2984,Z5264⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z7434 u89 89),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,Z2110,(R u48 (R u32 Z3283 32) 48),(R Z6170 u74 74)⟩,⟨⟨Z1129,(R Z7633 u89 89),Z1129,Z1129⟩,Z2301,Z3756,Z6534⟩,⟨⟨(R (R Z1513 u89 89) u95 95),Z7740,(R (R Z1513 u89 89) u95 95),(R (R Z1513 u89 89) u95 95)⟩,(R u112 Z2481 112),Z4779,Z7083⟩⟩,⟨⟨⟨Z295,Z7313,Z295,Z295⟩,Z1931,Z3037,Z5501⟩,⟨⟨Z681,Z7458,Z681,Z681⟩,Z2159,Z3418,Z6246⟩,⟨⟨(R u32 Z1215 32),Z7656,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2340,Z3831,Z6642⟩,⟨⟨(R u96 Z1548 96),Z7769,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u118 (R u113 Z2712 113) 118),Z4980,Z7133⟩⟩,⟨⟨⟨(R u68 Z386 68),(R Z7345 u89 89),(R u68 Z386 68),(R u68 Z386 68)⟩,Z1996,(R (R Z3131 u53 53) u57 57),Z5745⟩,⟨⟨Z765,(R Z7515 u89 89),Z765,Z765⟩,Z2203,Z3555,Z6314⟩,⟨⟨Z1330,Z7686,Z1330,Z1330⟩,(R u112 Z2375 112),Z3874,Z6952⟩,⟨(R u96 (R Z1658 u95 95) 96),(R u118 Z2780 118),Z5100,(R Z7198 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19027 ok19027)
